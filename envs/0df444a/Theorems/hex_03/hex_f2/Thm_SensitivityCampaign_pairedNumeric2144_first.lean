-- Prove2me | Theorems.hex_03.hex_f2.Thm_SensitivityCampaign_pairedNumeric2144_first
-- name    : SensitivityCampaign.pairedNumeric2144_first
-- status  : Proved
-- author  : @Robin Kothari
-- created : 2026-11-29T10:23:25.881829+00:00
-- url     : https://prove2.me/theorems/03f2981e-568f-5b93-8e34-5042cd432b77
-- title:
--   Paired numerical transfers in the first five-stage period
-- statement:
--   In the first period of the certificate, every selected upward witness passes the gain check and every ordered pair of ranks passes the downward witness check in all four paired stages.
-- source:
--   Ten-stage elementary profile certificate for a separation exponent of 2.144.

import Definitions.hex_80.hex_fd.Def_SensitivityPairedCertificate2144

theorem SensitivityCampaign.pairedNumeric2144_first :
    ((∀ code ∈ Lean214.Numeric144.pairedCodes1,
      Lean214.Numeric144.pairedGainOK 1 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 1 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes2,
      Lean214.Numeric144.pairedGainOK 2 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 2 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes3,
      Lean214.Numeric144.pairedGainOK 3 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 3 i j)) ∧
    ((∀ code ∈ Lean214.Numeric144.pairedCodes4,
      Lean214.Numeric144.pairedGainOK 4 (Lean214.Numeric144.gainA code)
        (Lean214.Numeric144.gainC code) = true) ∧
    (∀ i j : Fin 10, i ≤ j → Lean214.Numeric144.pairedLossWitnessOK 4 i j)) := by sorry
