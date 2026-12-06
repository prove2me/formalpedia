-- Prove2me | solution 1 for Formalism.L2.DIV.nb_le_VV
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:40.591478+00:00
-- url     : https://prove2.me/submissions/caf90ba7-38ff-443f-89e8-acf9c59aad76

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_21.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanLocalIff
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Theorems.hex_1d.hex_8b.Thm_Formalism_L2_DIV_nb_global
import Theorems.hex_b7.hex_9d.Thm_Formalism_L2_DIV_nb_nabStd_le_VV
import Theorems.hex_3a.hex_dc.Thm_Formalism_L2_DIV_nb_osmul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
local notation "Ow" => Formalism.L2.Col.Ow
theorem solution {lam : ι → DomWeight n} {T : Submodule (𝓞 K) (Pol K ι n)} (hc : NbComm lam T)
    (M : ι → Submodule (𝓞 K) (Fin n → K)) (hM : ∀ τ, Submodule.IsLattice K (M τ)) (F : Pol K ι n)
    (hF : F ∈ transLat lam T M) : F ∈ VV K lam := by
  obtain ⟨e, he, h1, -⟩ := nb_global hc M hM
  have h := nb_nabStd_le_VV lam _ (h1 F hF)
  rw [nb_osmul] at h
  have he' : algebraMap (𝓞 K) K e ≠ 0 := by
    rwa [Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  have := (VV K lam).smul_mem (algebraMap (𝓞 K) K e)⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ he', one_smul] at this
