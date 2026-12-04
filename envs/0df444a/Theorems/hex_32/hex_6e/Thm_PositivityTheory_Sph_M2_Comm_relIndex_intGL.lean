-- Prove2me | Theorems.hex_32.hex_6e.Thm_PositivityTheory_Sph_M2_Comm_relIndex_intGL
-- name    : PositivityTheory.Sph.M2.Comm.relIndex_intGL
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:16:41.139711+00:00
-- url     : https://prove2.me/theorems/326e0b07-a42c-5bd5-bada-5ad299de1283
-- title:
--   Comm: rel Index int GL
-- statement:
--   The Comm construction uses the rel Index int GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemRangeOfEntries.lean#L194-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/MemRangeOfEntries.lean#L194-L207

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_07.hex_40.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemRangeOfEntries
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open PositivityTheory.Sph.M2.Comm
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem PositivityTheory.Sph.M2.Comm.relIndex_intGL (ϖ : L) (c : L →+* L) (q : ℕ) (h : IsUnramInv ϖ c q) (m : ℕ) (p : GL (Fin m ⊕ Fin m) L) :
    ((IntGL L m).map (MulAut.conj p).toMonoidHom).relIndex (IntGL L m) ≠ 0 := by sorry
