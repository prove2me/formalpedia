-- Prove2me | solution 2 for GlobalTheory.Cyc.GradedTorsion.torsion_killed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:16.662087+00:00
-- url     : https://prove2.me/submissions/8123c189-0f3e-47f2-b712-97ddf0d9b422

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_89.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAdicModuleIff
import Definitions.hex_23.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeTateBasisOfCrystallineOverKsStatement
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateBasisOfIsDecompletionAtLevelStatement
import Definitions.hex_07.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBallStatement
import Definitions.hex_2a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompletionFrameOfLatticeStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiGradedPieceIsoTwistedOCStatement
import Definitions.hex_70.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordEquivariant
import Theorems.hex_8e.hex_2f.Thm_GlobalTheory_Cyc_GradedTorsion_of_basis
import Theorems.hex_b1.hex_c6.Thm_GlobalTheory_T_exists_continuous_galoisLatticeMatrix_integral
import Theorems.hex_fa.hex_13.Thm_GlobalTheory_T_exists_decompletion_frame_of_lattice
import Theorems.hex_a4.hex_8f.Thm_GlobalTheory_T_exists_hodgeTateBasis_of_crystalline_over_Ks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open Topology Filter TensorProduct Matrix
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.GradedTorsion
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Cyc.GradedTorsion
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), adm7 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let S := sit D.loc HW l (D.locA l) K s LL h; let E : S.Comparison₂ := ((F l).E K s LL h).tie; ∀ (T : LocLat S.G S.Qp S.LL S.O) (M0 h0 : ℕ) (i : ℤ) (hle : Gj K (mN l s (M0 + h0)) ≤ GK K), HypW S E T M0 h0 → letI := zlMod LL T; letI : TopologicalSpace (TensorProduct ℤ_[l] ↥T.L.T (Qab (AinfSub l) (xiU (D.locA l)) i (i + 1))) := (Ideal.span {(l : ℤ_[l])}).adicModuleTopology _; TorsKilledBy (repQ (D.locA l) (Gj K (mN l s (M0 + h0))) ((actTZ LL T).comp (Subgroup.inclusion hle)) i (i + 1)) (l : ℤ_[l]) ((l : ℤ_[l]) ^ (2 + max 1 (rI l (mN l s (M0 + h0)) (Jset S T) i))) := by
  intro D HW F h7 l _ K s LL h S E T M0 h0 i hle hW
  have hsm : s ≤ mN l s (M0 + h0) := by unfold mN; omega
  have hlev : Lev l (mN l s (M0 + h0)) :=
    ⟨le_trans h.1 hsm, fun h2 => le_trans (h.2.1 h2) hsm⟩
  have h1 := (GlobalTheory.T.exists_continuous_galoisLatticeMatrix_integral l K LL T).1
  refine h1.elim fun d h1 => h1.elim fun M h1 => h1.elim fun A hM => ?_
  have h2 := GlobalTheory.T.exists_decompletion_frame_of_lattice D HW F l K s LL h T M0 h0 hW d M A hM
  refine h2.elim fun Dm h2 => h2.elim fun U h2 => h2.elim fun g hD => ?_
  have h3 := GlobalTheory.T.exists_hodgeTateBasis_of_crystalline_over_Ks D HW F h7 l K s LL h T hW.1 d M A hM _ hsm
  refine Exists.elim hM fun b hb => ?_
  exact @of_basis l _ (D.loc l) (D.locA l) K _ _ (zlMod LL T) _ hlev
    ((actTZ LL T).comp (Subgroup.inclusion hle)) i _ h3.1 d M U b
    (fun σ => hb.1 (Subgroup.inclusion hle σ)) Dm g hD.1 h3.2
end GlobalTheory.Cyc.GradedTorsion
