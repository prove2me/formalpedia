-- Prove2me | solution 1 for GlobalTheory.SgGlob.ModFam.lastOne_ptMod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:22.636304+00:00
-- url     : https://prove2.me/submissions/901474d3-ef66-4a85-9ad1-cec1c1df837c

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_42.hex_95.Thm_GlobalTheory_SgGlob_ModFam_blocksMod_concat
import Theorems.hex_c2.hex_64.Thm_GlobalTheory_SgGlob_lastOne_iff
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
theorem solution (r : ℕ) (p : HeightOneSpectrum (𝓞 F)) {n : ℕ} (w : Pt E (n + 1)) :
    LastOne (X.ptMod r p w) ↔ LastOne w := by
  rw [lastOne_iff, lastOne_iff]
  constructor
  · rintro ⟨l, t, h⟩
    rcases List.eq_nil_or_concat w.blocks with e | ⟨l', b, e⟩
    · have := w.size
      simp [e] at this
    · rw [List.concat_eq_append] at e
      change X.blocksMod r p w.blocks = _ at h
      rw [e, blocksMod_concat] at h
      have h2 := List.append_inj_right' h rfl
      have h3 : b.2 = 1 := by simpa using (congrArg (List.map Prod.snd) h2)
      exact ⟨l', b.1, by rw [e, ← h3]⟩
  · rintro ⟨l, t, h⟩
    exact ⟨_, _, (congrArg (X.blocksMod r p) h).trans (X.blocksMod_concat r p l (t, 1))⟩
