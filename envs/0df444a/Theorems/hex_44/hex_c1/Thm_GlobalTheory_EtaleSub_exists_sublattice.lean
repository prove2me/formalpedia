-- Prove2me | Theorems.hex_44.hex_c1.Thm_GlobalTheory_EtaleSub_exists_sublattice
-- name    : GlobalTheory.EtaleSub.exists_sublattice
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:04:18.16242+00:00
-- url     : https://prove2.me/theorems/44c16071-eb2d-5ef1-8088-c3be863665cf
-- title:
--   Etale Sub: exists sublattice
-- statement:
--   The Etale Sub construction uses the exists sublattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FaithfullyFlatOfTie.lean#L399-L404
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FaithfullyFlatOfTie.lean#L399-L404

import Mathlib
import Definitions.hex_94.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExactOfTieLattice
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_9a.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubOfMemSpan
import Definitions.hex_79.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FaithfullyFlatOfTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.EtaleExact TensorProduct
open GlobalTheory GlobalTheory.EtaleSub

theorem GlobalTheory.EtaleSub.exists_sublattice : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (H : LocHW l P) (E : LocFon l P AI H) (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (D' : Submodule (H.W K s LL h).EE ((H.W K s LL h).DD T)), (∀ x ∈ D', (H.W K s LL h).φD T x ∈ D') → (∀ g, ∀ x ∈ D', (H.W K s LL h).γD T g x ∈ D') → ∃ (T' : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (ι : LatHom T'.L T.L), Function.Injective ι.f ∧ LinearMap.range ((H.W K s LL h).map ι) = D' := by sorry
