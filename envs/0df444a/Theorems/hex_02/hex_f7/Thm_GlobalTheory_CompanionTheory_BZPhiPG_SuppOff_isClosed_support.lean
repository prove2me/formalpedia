-- Prove2me | Theorems.hex_02.hex_f7.Thm_GlobalTheory_CompanionTheory_BZPhiPG_SuppOff_isClosed_support
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.SuppOff.isClosed_support
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:32:08.713238+00:00
-- url     : https://prove2.me/theorems/02f70bc0-87e5-5d6a-946c-d40088940d1a
-- title:
--   Supp Off: is Closed support
-- statement:
--   The Supp Off construction uses the is Closed support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportCompactModParabolicOffClosed.lean#L13-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SupportCompactModParabolicOffClosed.lean#L13-L34

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportCompactModParabolicOffClosed
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.SuppOff
variable {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.CompanionTheory.BZPhiPG.SuppOff.isClosed_support (H : Subgroup G) (σ : Representation ℂ H W) (f : smoothPart (ind H σ)) :
    IsClosed {c : G | f.1.1 c ≠ 0} := by sorry
