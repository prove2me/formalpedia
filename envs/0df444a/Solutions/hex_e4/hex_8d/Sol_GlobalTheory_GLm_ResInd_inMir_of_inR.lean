-- Prove2me | solution 1 for GlobalTheory.GLm.ResInd.inMir_of_inR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:33:04.145556+00:00
-- url     : https://prove2.me/submissions/13561ec4-854c-45fc-8ba5-fccb2375cb44

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b4.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFielStatement
import Definitions.hex_74.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionBlockDiagEqHarishChandraGelfan
import Theorems.hex_7b.hex_7d.Thm_GlobalTheory_GLm_ResInd_inR_iff_ent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ResInd
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.ResInd
theorem _root_.solution {i n : ℕ} (hi : i < n) {M : Mt g n} (h : InR i M) : InMir M := by
  rw [inR_iff_ent] at h
  intro r c hr
  have hM : M r c = entN M r c := by rw [entN, dif_pos ⟨r.2, c.2⟩]
  rw [hM]
  rcases lt_or_ge (c : ℕ) i with hc | hc
  · rw [h.1 r c hc (by omega), Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
  · rcases lt_or_eq_of_le (show (c : ℕ) ≤ r by omega) with hcr | hcr
    · rw [(h.2 r c hc r.2).1 hcr, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
    · have e : c = r := Fin.ext hcr
      rw [e, Matrix.one_apply_eq]
      exact (h.2 r r (by omega) r.2).2 rfl
end GlobalTheory.GLm.ResInd
