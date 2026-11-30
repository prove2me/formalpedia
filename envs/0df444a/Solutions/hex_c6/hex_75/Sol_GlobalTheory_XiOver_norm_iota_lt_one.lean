-- Prove2me | solution 1 for GlobalTheory.XiOver.norm_iota_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:20:37.8631+00:00
-- url     : https://prove2.me/submissions/b1dd3ef6-297d-4afd-8eef-430954137a4b

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_0a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockCharIntegral
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_28.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormEqOneOfCompact
import Theorems.hex_9e.hex_dc.Thm_GlobalTheory_XiOver_norm_iota_le_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_13.hex_6a.Thm_GlobalTheory_CoeffEmbedding_exists_pow_le_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.XiOver
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)
namespace GlobalTheory.XiOver
theorem _root_.solution {c : N.O i} (hc : c ∈ IsLocalRing.maximalIdeal (N.O i)) :
    ‖iotaOQ N A i c‖ < 1 := by
  obtain ⟨e, he⟩ := GlobalTheory.CoeffEmbedding.exists_pow_le_span N A i
  have h1 : c ^ e ∈ Ideal.span {((N.l i : ℕ) : N.O i)} := he (Ideal.pow_mem_pow hc e)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 h1
  have hl : ‖iotaOQ N A i ((N.l i : ℕ) : N.O i)‖ < 1 := by
    rw [map_natCast, ← map_natCast (algebraMap ℚ_[N.l i] (Qbar (N.l i))), norm_algebraMap']
    exact Padic.norm_p_lt_one
  by_contra h
  rw [not_lt] at h
  have h2 := one_le_pow₀ h (n := e)
  rw [← norm_pow, ← map_pow, hb, map_mul, norm_mul] at h2
  exact absurd ((mul_le_of_le_one_right (norm_nonneg _) (norm_iota_le_one N A i b)).trans_lt hl) (not_lt.2 h2)
end GlobalTheory.XiOver
