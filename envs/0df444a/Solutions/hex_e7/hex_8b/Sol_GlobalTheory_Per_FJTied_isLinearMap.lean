-- Prove2me | solution 1 for GlobalTheory.Per.FJTied.isLinearMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:15:55.578479+00:00
-- url     : https://prove2.me/submissions/06709354-3dfd-41c4-a157-0d7a443c50f2

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Theorems.hex_9f.hex_7e.Thm_GlobalTheory_Per_FJDat_isIsoSub
import Theorems.hex_28.hex_6d.Thm_GlobalTheory_Per_isAniso_Xs
import Theorems.hex_37.hex_cc.Thm_GlobalTheory_Per_one_lt_rank_Xs
import Theorems.hex_07.hex_95.Thm_GlobalTheory_Per_IsFJPos_isLinearMap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_45.hex_c2.Thm_GlobalTheory_AutFunCompare_embRel_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA idemFin idemInf IsProbPair)
open GlobalTheory.BesselCompare (eMat)
open GlobalTheory.WeilTieCompare (kap kapT IsChange)
open scoped TensorProduct
open GlobalTheory GlobalTheory.Per
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X} {Wl : WeilTied D X T}
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.Per
namespace FJTied
theorem _root_.solution (J : FJTied Wl) (hI : FJInt D)
    (hN : ∀ (B : HSp D) (ρ : ℕ) (e : Matrix (Fin B.rank) (Fin ρ) D.host.E), IsIsoSub B e → ∃ ν 𝓝, IsUnitN B e ν 𝓝)
    (t j : ℕ) (hj : j < D.R.m) (ho : Odd j) {μ 𝓕} (hv : IsVolPair D (X.Xs t j) μ 𝓕)
    (p : X.Pos (X.Xs t j) (X.Ys t j) (X.iXYs t j)) (φ F) : IsLinearMap ℂ fun σ => X.Bj t j p σ φ F := by
  obtain ⟨d, hd⟩ := J.fj_only t j hj ho p
  obtain ⟨ν, 𝓝, hν⟩ := hN _ _ _ d.isIsoSub
  have hs := fun g => (GlobalTheory.AutFunCompare.embRel_iff _ _ _ d.isom _ g).2 rfl
  have ha := isAniso_Xs T t hj.le
  exact hd.isLinearMap hv hν hs (Or.inl ha) F fun Φ =>
    hI X T Wl _ _ _ _ d (one_lt_rank_Xs X t hj.le) ha μ 𝓕 hv.1.1 hv.2 ν 𝓝 hν _ hs Φ _ _ (T.ev_aut _ _) (T.ev_aut _ _)
end FJTied
end GlobalTheory.Per
