-- Prove2me | Theorems.hex_42.hex_95.Thm_GlobalTheory_SgGlob_ModFam_blocksMod_concat
-- name    : GlobalTheory.SgGlob.ModFam.blocksMod_concat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:42:40.215495+00:00
-- url     : https://prove2.me/theorems/4295741f-3fd6-50d2-8bc7-259abeaa973c
-- title:
--   Mod Fam: blocks Mod concat
-- statement:
--   The Mod Fam construction uses the blocks Mod concat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FractionFieldToGenericStalkAlgebraMapEq.lean#L287-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FractionFieldToGenericStalkAlgebraMapEq.lean#L287-L298

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
open GlobalTheory GlobalTheory.SgGlob
open GlobalTheory.SgGlob.ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)

theorem GlobalTheory.SgGlob.ModFam.blocksMod_concat (r : ℕ) (p : HeightOneSpectrum (𝓞 F)) (l : List (Eˣ × ℕ+)) (b : Eˣ × ℕ+) :
    X.blocksMod r p (l ++ [b]) = X.blocksMod r p l ++
      [(X.tmodU (nu r (l.map fun c => (c.2 : ℕ)).sum b.2) b.2 p b.1, b.2)] := by sorry
