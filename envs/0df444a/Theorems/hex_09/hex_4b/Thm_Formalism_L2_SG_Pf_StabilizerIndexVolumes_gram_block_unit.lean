-- Prove2me | Theorems.hex_09.hex_4b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_gram_block_unit
-- name    : Formalism.L2.SG.Pf.StabilizerIndexVolumes.gram_block_unit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:49:10.925228+00:00
-- url     : https://prove2.me/theorems/094be484-266d-4c2e-8a1e-6135c59e3ca9
-- title:
--   Stabilizer Index Volumes: gram block unit
-- statement:
--   The Stabilizer Index Volumes construction uses the gram block unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/GramBlockUnit.lean#L27-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StabilizerIndexVolumes/GramBlockUnit.lean#L27-L106

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_78.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_GramBlockUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.SG.Pf.StabilizerIndexVolumes.gram_block_unit {r : ℕ} (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : E) (hTs : star T = T)
    (hT's : star T' = T') (hZ : IsUnit Z.det)
    (hG : Formalism.MainNotions.S.leadMinorE Z (r + 1) * star (Formalism.MainNotions.S.leadMinorE Z (r + 1)) -
      T * T' * (Formalism.MainNotions.S.leadMinorE Z r * star (Formalism.MainNotions.S.leadMinorE Z r)) ≠ 0)
    (Gr : Matrix (Fin (r + 1) ⊕ Fin (r + 1)) (Fin (r + 1) ⊕ Fin (r + 1)) E)
    (h11 : ∀ a b, Gr (Sum.inl a) (Sum.inl b) = if a = Fin.last r ∧ b = Fin.last r then -T else 0)
    (h12 : ∀ a b, Gr (Sum.inl a) (Sum.inr b) = Z a b)
    (h21 : ∀ a b, Gr (Sum.inr a) (Sum.inl b) = star (Z b a))
    (h22 : ∀ a b, Gr (Sum.inr a) (Sum.inr b) = if a = Fin.last r ∧ b = Fin.last r then -T' else 0) :
    IsUnit Gr.det := by sorry
