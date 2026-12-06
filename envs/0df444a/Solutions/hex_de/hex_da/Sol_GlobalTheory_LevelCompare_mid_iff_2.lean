-- Prove2me | solution 2 for GlobalTheory.LevelCompare.mid_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:41:12.961246+00:00
-- url     : https://prove2.me/submissions/c9ecb617-f23b-4a83-aa17-0752f9967e86

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_2d.hex_e4.Thm_GlobalTheory_LevelCompare_spanAt_iff
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_b6.hex_24.Thm_GlobalTheory_DeRhamSplit_card_emb
import Theorems.hex_19.hex_4f.Thm_GlobalTheory_MemLoc_IsTiltOf_pow_eq_one
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_NL_CompD_component_tied
import Theorems.hex_3c.hex_8b.Thm_GlobalTheory_NL_Points_card_emb
import Theorems.hex_8f.hex_00.Thm_GlobalTheory_NL_Points_pt_props
import Theorems.hex_80.hex_27.Thm_GlobalTheory_NL_Points_unramifiedSubfield_le_cyclotomicExt
import Theorems.hex_ab.hex_25.Thm_GlobalTheory_NL_WDiv_root_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (H : LocHW l P) {K : FinExt l} {s : ℕ}
  {LL : FinExt l} (h : Good K s LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
  (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1)
set_option maxHeartbeats 1000000
namespace GlobalTheory.LevelCompare
theorem _root_.solution (ht : LocTied l P AI) (hT : IsCrys (P.PD K) T.ρ) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (hpt : GlobalTheory.NL.Pt H h i ζ τ) : SpanAt (H.W K s LL h) T i ζ τ ↔ CoeffAt (H.W K s LL h) T i ζ τ := by
  have hl : l.Prime := Fact.out
  haveI : CharZero ↥LL.1 := algebraRat.charZero _
  haveI : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  haveI : FiniteDimensional ℚ_[l] ↥K.1 := K.2
  haveI : FiniteDimensional ℚ_[l] ↥(K0 K) := (P.PD K).finK₀
  haveI : IsFractionRing ↥(OL LL) ↥LL.1 := integralClosure.isFractionRing_of_finite_extension ℚ_[l] ↥LL.1
  obtain ⟨hζ, hτ, ι, hι⟩ := GlobalTheory.NL.Points.pt_props H h i ζ τ hpt
  obtain ⟨c1, -, c3, -⟩ := GlobalTheory.NL.CompD.component_tied ht K LL T (GlobalTheory.NL.Points.card_emb h K.1 h.2.2.1)
    (GlobalTheory.NL.Points.card_emb h (K0 K) (GlobalTheory.NL.Points.unramifiedSubfield_le_cyclotomicExt K s)) hT τ ι hι.2.2 _ hτ
  exact spanAt_iff _ T i ζ hT τ (by rwa [P.PD_p, H.W_s])
    (GlobalTheory.NL.WDiv.root_integral LL (pow_pos hl.pos s) hζ.pow_eq_one) ι hι.2.2 c1 c3
end GlobalTheory.LevelCompare
