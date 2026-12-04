-- Prove2me | solution 1 for Formalism.L2.DIV.DefFam.etaJ_ramw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:15:42.57277+00:00
-- url     : https://prove2.me/submissions/c94a9bf1-5649-434e-b438-7c062c4e8f7d

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_56.hex_92.Thm_Formalism_L2_DIV_DefFam_etaJ_units
import Theorems.hex_f1.hex_64.Thm_Formalism_L2_DIV_lf_eW_eq_ramw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open CyclotomicLifting
open CyclotomicLifting
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.L2.DIV.DefFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] (F : DefFam K G Pl0 T J) (P : Subgroup G) (ψ : P →* Kˣ) (Zs : DefSub F.amb)
namespace Formalism.L2.DIV.DefFam
theorem _root_.solution (j : J) (t : T) (w : HeightOneSpectrum (𝓞 K)) :
    ((F.etaJ P ψ Zs j t w : ℚ) : ℝ) * (ramw w : ℝ) = (F.etaJW P ψ Zs j t w : ℝ) := by
  rw [← lf_eW_eq_ramw]
  have h := etaJ_units F P ψ Zs j t w
  first
  | exact_mod_cast h
  | (have h' := congrArg (fun x : ℚ => (x : ℝ)) h
     push_cast at h' ⊢
     exact h')
end Formalism.L2.DIV.DefFam
