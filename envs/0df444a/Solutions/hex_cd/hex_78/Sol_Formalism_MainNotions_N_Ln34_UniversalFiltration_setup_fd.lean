-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.setup_fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:24:03.740771+00:00
-- url     : https://prove2.me/submissions/0b27d7b0-5eee-4f9b-8a8d-e45b33f63340

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
import Theorems.hex_ef.hex_d6.Thm_Formalism_MainNotions_N_Ln34_UniversalFiltration_r_eq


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
    FiniteDimensional ↥LL.1 ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi ((HW l).W K 1 LL hG) T c) ∧ FiniteDimensional ↥LL.1 ↥(DdRE ((D.loc l).PD K) T.ρ τ) ∧
      finrank ↥LL.1 ↥(Formalism.MainNotions.DeltaInvariantLattices.ιDi ((HW l).W K 1 LL hG) T c) = r ∧ finrank ↥LL.1 ↥(DdRE ((D.loc l).PD K) T.ρ τ) = r := by
  have hr : r = finrank ↥LL.1 T.V := r_eq D HW F Cm hA hl K LL hG π' E hp9 T hT c r bL
  have hDiR := hDi l K LL hG T hT c
  have hdRR := hdR l K LL ⟨1, hG⟩ T hT τ
  exact ⟨Module.finite_of_finrank_pos (by omega), Module.finite_of_finrank_pos (by omega), by omega,
    by omega⟩
end Formalism.MainNotions.N.Ln34.UniversalFiltration
