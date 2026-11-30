-- Prove2me | solution 1 for GlobalTheory.Shin.HcAssoc.par_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:54:05.195198+00:00
-- url     : https://prove2.me/submissions/4bd4763a-de5d-4ff4-b8ed-53fbbe7026dc

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockParabolicSubgroupLeviProjectionStatement
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLAssoc
import Theorems.hex_02.hex_09.Thm_GlobalTheory_Shin_HcAssoc_ent_tl
import Theorems.hex_46.hex_b2.Thm_GlobalTheory_Shin_HcAssoc_ent_br
import Theorems.hex_48.hex_df.Thm_GlobalTheory_Shin_HcAssoc_inParM_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcAssoc
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.HcAssoc
theorem _root_.solution {a b c n : ℕ} (hn : n = a + b + c) (M : Matrix (Fin n) (Fin n) F) :
    (InParM (a + b) M ∧ InParM a (tl (a + b) M)) ↔ (InParM a M ∧ InParM b (br a (b + c) M)) := by
  simp only [inParM_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj ha => ?_, fun i j hi hj ha => ?_⟩
    · by_cases h : i < a + b
      · rw [← ent_tl M h (by omega : j < a + b)]
        exact h2 i j h hj ha
      · exact h1 i j hi (by omega) (by omega)
    · rw [ent_br M hi (by omega)]
      exact h1 _ _ (by omega) (by omega) (by omega)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj ha => ?_, fun i j hi hj ha => ?_⟩
    · by_cases h : j < a
      · exact h1 i j hi h (by omega)
      · have := h2 (i - a) (j - a) (by omega) (by omega) (by omega)
        rw [ent_br M (by omega) (by omega)] at this
        rwa [show a + (i - a) = i by omega, show a + (j - a) = j by omega] at this
    · rw [ent_tl M hi (by omega)]
      exact h1 _ _ (by omega) hj ha
end GlobalTheory.Shin.HcAssoc
