-- Prove2me | solution 1 for GlobalTheory.SgGlob.LocModel.IsUnitGen.mem_of_mul_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:19:14.279178+00:00
-- url     : https://prove2.me/submissions/b662e381-e79f-47fe-a129-000007fb57b0

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {K B : Type} [Field K] [ValuativeRel K] [CommRing B] [Algebra K B]
open GlobalTheory.SgGlob.LocModel.IsUnitGen
variable {cj : B ≃ₐ[K] B} {θ : B} {t n : K} (h : IsUnitGen cj θ t n)
include h
namespace GlobalTheory.SgGlob.LocModel.IsUnitGen
theorem _root_.solution {b : K} (hb : b * (t ^ 2 - 4 * n) ∈ 𝒪[K]) : b ∈ 𝒪[K] := by
  have := mul_mem hb h.disc_inv
  rwa [mul_inv_cancel_right₀ h.disc_ne] at this
end GlobalTheory.SgGlob.LocModel.IsUnitGen
