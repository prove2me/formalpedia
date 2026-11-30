-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalLiftFrames.universal_lift_valuation_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:20.353316+00:00
-- url     : https://prove2.me/submissions/243c1480-fe5f-4699-8094-cd27488ec255

import Definitions.hex_50.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_Imports
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_ac.hex_ae.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U1r2Basis
import Definitions.hex_be.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalLiftValuationPoints
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e7.hex_3d.Thm_Formalism_MainNotions_N_Ln34_UniversalLiftFrames_u1r2_pt
import Theorems.hex_84.hex_37.Thm_Formalism_MainNotions_N_Ln34_mem_NcS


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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalLiftFrames
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
namespace Formalism.MainNotions.N.Ln34.UniversalLiftFrames
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
    (hA : adm1 D HW F Cm) {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (ζ ζ' : ↥LL.1)
    (hpt : Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ τ) (hpt' : Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ' τ)
    (x : ((HW l).W K 1 LL hG).DD T) (hx : x ∈ NcS ((HW l).W K 1 LL hG) T (c - 1)) :
    valAt ((HW l).W K 1 LL hG) T c ζ x = valAt ((HW l).W K 1 LL hG) T c ζ' x := by
  have hP := u1r2_pt D HW F Cm hA K LL hG T hT c τ ζ hpt
  have hP' := u1r2_pt D HW F Cm hA K LL hG T hT c τ ζ' hpt'
  have hxN := ((mem_NcS _ T (c - 1) x).1 hx).1
  exact (LevelExpansions.V.valAt_eq ((Cm l).C K 1 LL hG).tie T hP ⟨x, hxN⟩).trans
    (LevelExpansions.V.valAt_eq ((Cm l).C K 1 LL hG).tie T hP' ⟨x, hxN⟩).symm
end Formalism.MainNotions.N.Ln34.UniversalLiftFrames
