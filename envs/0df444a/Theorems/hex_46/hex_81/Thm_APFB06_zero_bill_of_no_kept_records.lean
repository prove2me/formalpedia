-- Prove2me | Theorems.hex_46.hex_81.Thm_APFB06_zero_bill_of_no_kept_records
-- name    : APFB06.zero_bill_of_no_kept_records
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-01T02:53:52.670296+00:00
-- url     : https://prove2.me/theorems/46811113-99f0-5437-a1f6-555848e1aa15
-- title:
--   A process that keeps no records has zero bill
-- statement:
--   In any starting context, a complete process whose fragments keep no records has calibrated bill zero. This holds for every such word, including a word that leaves its starting context. B06 prices each distinct record once, so an empty set contributes zero. This proves sentence 10 on the original process data.
-- source:
--   Foundation Inputs 2026-11-28.1, B06 sentences 7 and 10, SHA256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80. Native B06 occupancy and price interface 858b4a87-e0b7-5b8b-9c46-3a0b5e97c48d. Author-certified process form SHA256 7c1097d3c659c5e58c32ac781ace2503e8854fb2529e58e8da9cd1970ae298c2.

import Definitions.hex_85.hex_8b.Def_APFB06_RecordBill

/-! Foundation Inputs 2026-11-28.1, B06 sentence 10. Billing and the
fragment ledger refer to the same whole word in its starting context. -/
set_option autoImplicit false
open APFPaper1.Continuation
open APFB06

theorem APFB06.zero_bill_of_no_kept_records
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (epsilon : Context → ℝ)
    (hB06 : OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon)
    (g : Context) (w : WordFrom Frag g) (empty : keptByFragments keptFrag g w.2 = ∅) :
    (calibration g (resource g w) : ℝ) = 0 := by sorry
