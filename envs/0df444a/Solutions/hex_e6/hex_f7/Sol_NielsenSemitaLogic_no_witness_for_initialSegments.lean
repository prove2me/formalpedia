-- Prove2me | solution 1 for NielsenSemitaLogic.no_witness_for_initialSegments
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:23:40.334661+00:00
-- url     : https://prove2.me/submissions/17f5ffa0-2373-402d-ba6b-3224eb6bb728

import Mathlib
import Definitions.hex_06.hex_b7.Def_NS_LevinCover
import Definitions.hex_6e.hex_b5.Def_NS_Encoding
import Definitions.hex_04.hex_d8.Def_NS_Charge
open NielsenSemitaLogic
theorem solution :
    ¬ ∃ (E : SATEncoding initialSegments) (C : CompactClosure E) (H : HopfCharge E),
      AllBoundaryCharged E C H := by
  rintro ⟨E, C, H, hall⟩
  let _ := E.top
  have hmono : Monotone E.openStage := monotone_nat_of_le_succ E.openStage_nested
  have hcov : CoversClosure E C := by
    intro x hx
    by_cases hx2 : ∃ φ, E.encode φ = x
    · obtain ⟨φ, rfl⟩ := hx2
      exact Set.mem_iUnion.2 ⟨φ, (E.encode_respects φ φ).1 (le_refl φ)⟩
    · push Not at hx2
      obtain ⟨q, hq⟩ := hall x hx hx2
      exact Set.mem_iUnion.2 ⟨q, H.charge_in_stage x q hq⟩
  obtain ⟨K, hK⟩ := C.isCompact.elim_directed_cover E.openStage
    (fun k => E.openStage_isOpen k) hcov hmono.directed_le
  have h := (E.encode_respects K (K+1)).2 (hK (C.contains_image (K+1)))
  simp [initialSegments] at h
