-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.setup_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:34:10.37704+00:00
-- url     : https://prove2.me/submissions/a6608dff-03b9-4b4a-bc1b-3f012921b3a0

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
import Theorems.hex_cd.hex_78.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_setup_fd
import Theorems.hex_0b.hex_e2.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_dR_le
import Theorems.hex_d1.hex_e9.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_match_fil
import Theorems.hex_f8.hex_d9.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_oth_disj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.N.Ln34.UniversalFiltration
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hA : adm1 D HW F Cm) (hdR : DdRFull D) (hDi : DiRank D HW F Cm) {l : ℕ} [Fact l.Prime] (hl : l ≠ 2)
    (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (ζ : ↥LL.1)
    (hpt : Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ τ)
    (r : ℕ) (bL : Basis (Fin r) ↥(OL LL) (LcQ ((HW l).W K 1 LL hG) T π' c)) (rep : Fin r → ((HW l).W K 1 LL hG).DD T)
    (hrep : ∀ k, rep k ∈ NcS ((HW l).W K 1 LL hG) T (c - 1)) (hbrep : ∀ k, bL k = mkL ((HW l).W K 1 LL hG) T π' c (rep k) (hrep k))
    (hrpos : 0 < r) :
    Disjoint (Formalism.MainNotions.DeltaInvariantLattices.ιDi ((HW l).W K 1 LL hG) T c) (⨆ (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (_ : τ' ≠ τ), DdRE ((D.loc l).PD K) T.ρ τ') ∧ ∀ a : ℤ, finrank ↥LL.1 ↥((Formalism.MainNotions.DeltaInvariantLattices.ιDi ((HW l).W K 1 LL hG) T c) ⊓ (FildR ((D.loc l).PD K) T.ρ τ a ⊔ (⨆ (τ' : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (_ : τ' ≠ τ), DdRE ((D.loc l).PD K) T.ρ τ'))) = finrank ↥LL.1 ↥(FildR ((D.loc l).PD K) T.ρ τ a) := by
  obtain ⟨h1, h2, hI, hD⟩ := setup_fd D HW F Cm hA hdR hDi hl K LL hG π' E hp9 T hT c τ ζ hpt r bL rep hrep hbrep hrpos
  have hp4 : Formalism.MainNotions.DeltaInvariantLattices.p4 ((HW l).W K 1 LL hG) (Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG) T := (hA l K 1 LL hG).2.2.2.1 T hT
  have : FiniteDimensional ℚ_[l] ↥K.1 := ((D.loc l).PD K).finK
  have hDO := oth_disj ((D.loc l).PD K) T.ρ τ
  have hDI := dR_le ((HW l).W K 1 LL hG) T c hp4 hpt
  obtain ⟨hIO, hFil⟩ := match_fil _ _ _ hDO (by rw [hI, hD]) hDI
  exact ⟨hIO, fun a => hFil _ inf_le_left⟩
end Formalism.MainNotions.N.Ln34.UniversalFiltration
