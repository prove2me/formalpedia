-- Prove2me | solution 1 for UpperTheory.V.PropA.shaLeV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:04:32.402696+00:00
-- url     : https://prove2.me/submissions/88cddae8-35c2-4270-8146-88e8ed2bb17b

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_CokLenLeOfRangeLe
import Definitions.hex_50.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_Formula
import Definitions.hex_4a.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_ShaLeV
import Theorems.hex_5e.hex_f5.Thm_GlobalTheory_TateLimit_finite_level
import Theorems.hex_24.hex_bd.Thm_GlobalTheory_TateLimit_ptShaAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V UpperTheory.V.PropA Formalism.GaloisCohomology
namespace UpperTheory.V.PropA
theorem _root_.solution :
    GlobalTheory.Published.PoitouTateDuality → LocalFinitenessK → LocalTateDualityK →
      ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (l : ℕ) [Fact l.Prime],
        PTCase F l → ∀ (D : LData F Ω l) (e : ℤ), shaLen D e ≤ VLen D e := by
  intro hPT hLF hLT F Ω _ _ _ _ _ l _ hc D e
  have hfl := fun r hr => GlobalTheory.TateLimit.finite_level D e hPT hc r hr
  have hsa : PTShaAt D e := GlobalTheory.TateLimit.ptShaAt D e hLF hLT (fun r hr => (hfl r hr).1)
    (fun r hr => (hfl r hr).2.1) (hfl 1 one_pos).2.2
  rw [VLen, ← hsa hc]
  exact Module.length_le_of_injective (f := (Sha2Zl D e).subtype) (hf := Subtype.val_injective)
end UpperTheory.V.PropA
