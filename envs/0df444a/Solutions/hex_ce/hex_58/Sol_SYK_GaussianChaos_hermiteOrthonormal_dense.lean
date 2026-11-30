-- Prove2me | solution 1 for SYK.GaussianChaos.hermiteOrthonormal_dense
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:51.647759+00:00
-- url     : https://prove2.me/submissions/0432a6e0-a4e0-4e36-8cae-0e87605d656f

module
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
public import Theorems.hex_1c.hex_bc.Thm_SYK_GaussianChaos_mvPolynomialLp_dense
public import Theorems.hex_eb.hex_78.Thm_SYK_GaussianChaos_hermiteOrthonormal_dense_of_mvPolynomialLp_dense


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι] :
    (Submodule.span ℝ (Set.range (hermiteOrthonormal (ι := ι)))).topologicalClosure
      = ⊤ :=
  hermiteOrthonormal_dense_of_mvPolynomialLp_dense mvPolynomialLp_dense
end SYK.GaussianChaos
