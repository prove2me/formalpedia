-- Prove2me | solution 1 for DrgBannaiItoQuantumRicci.drg_master_entry_reduction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T08:58:54.735542+00:00
-- url     : https://prove2.me/submissions/954d08b5-ff68-4982-8a7a-287d6cba3823


theorem solution (v k a1 c2 a2uv : Int) :
    let bare_diag := (2 + 2 * k + a1) * c2 * v * k
    let q2_diag   := 4 * (k - 1 - a1) * v * k
    let cJ_term   := 4 * c2 * (v - 1)
    let rhs_diag  := 4 * a1 * v * k + ((2 * k + a1) * c2 - 4 * k + 4 * c2) * v * k
                     - (2 * c2 - 4) * v * k - 4 * c2 * (v - 1)
    let bare_adj  := (-2) * c2 * v * k
    let q2_adj    := 4 * (a1 - 1 - a2uv) * v * k
    let rhs_adj   := 4 * (a2uv - a1) * v * k - (2 * c2 - 4) * v * k - 4 * c2 * (v - 1)
    let bare_non  := 2 * c2 * v * k
    let q2_non    := 4 * (c2 - 1 - a2uv) * v * k
    let rhs_non   := 4 * a2uv * v * k - (2 * c2 - 4) * v * k - 4 * c2 * (v - 1)
    (bare_diag - q2_diag - cJ_term = rhs_diag) ∧
    (bare_adj  - q2_adj  - cJ_term = rhs_adj) ∧
    (bare_non  - q2_non  - cJ_term = rhs_non) := by
  intros
  first
    | (exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›) ‹_›)
    | (exact Int.mul_nonneg (Int.mul_nonneg ‹_› ‹_›) ‹_›)
    | (exact Int.mul_nonneg ‹_› ‹_›)
    | grind
    | omega
