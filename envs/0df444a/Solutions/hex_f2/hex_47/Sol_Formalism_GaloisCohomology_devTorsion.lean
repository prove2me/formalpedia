-- Prove2me | solution 1 for Formalism.GaloisCohomology.devTorsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:35:03.030744+00:00
-- url     : https://prove2.me/submissions/a00a6062-46dd-474a-81a5-e0b363d7ee63

import Definitions.hex_95.hex_80.Def_Formalism_GaloisCohomology_StatementAlg
import Definitions.hex_11.hex_5b.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_DevTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GaloisCohomology
namespace Formalism.GaloisCohomology
theorem _root_.solution : DevTorsion := by
  rintro R _ A B C _ _ _ _ _ _ f g ϖ c' c'' hex hker hA hC b ⟨k, hk⟩
  have hgb : ϖ ^ c'' • g b = 0 := hC _ ⟨k, by rw [← map_smul, hk, map_zero]⟩
  obtain ⟨a, ha⟩ : ϖ ^ c'' • b ∈ Set.range f := (hex _).1 (by rw [map_smul]; exact hgb)
  have hfa : f (ϖ ^ k • a) = 0 := by
    rw [map_smul, ha, smul_smul, mul_comm, ← smul_smul, hk, smul_zero]
  obtain ⟨j, hj⟩ := hker _ hfa
  have ha0 : ϖ ^ c' • a = 0 := hA a ⟨j + k, by rw [pow_add, mul_smul, hj]⟩
  rw [pow_add, mul_smul, ← ha, ← map_smul, ha0, map_zero]
end Formalism.GaloisCohomology
