-- Prove2me | Theorems.hex_01.hex_4a.Thm_GlobalTheory_DownLift_HypAvg_termAt
-- name    : GlobalTheory.DownLift.HypAvg.termAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:47:55.997605+00:00
-- url     : https://prove2.me/theorems/014a260b-1ce4-5abc-b807-ce44fd94865a
-- title:
--   Hyp Avg: term At
-- statement:
--   The Hyp Avg construction uses the term At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchrodingerHyperplaneAveragesVanish.lean#L102-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SchrodingerHyperplaneAveragesVanish.lean#L102-L163

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_a4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersRamificationLevelPlaces
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_d7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceAdjointMatrixIsCoordinateEquivariant
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_3c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftBlockDiagReductionToFlagGroupStatement
import Definitions.hex_07.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MirabolicHyperplaneAverageSupportResidueGLStatement
import Definitions.hex_ba.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerHyperplaneAveragesVanish
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.HypAvg
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.DownLift.HypAvg.termAt (R : RealDat D A Ks) (hL : R.toLevCh.Is A.μ0) (hω : R.thP_ωP) (i : Fin D.R.m) (t : T)
    (PP : Pl D.host.E) (hPP : PP ∈ R.Pg) {v : FinPl D} (φ : SplitProj D v) (e : Formalism.L2.Theta.AE D) (he : IsIdemOf φ e)
    (red : OI v →+* kP PP) (ρk : IsLocalRing.ResidueField (OI v) ≃+* kP PP)
    (hρ : ∀ a : OI v, ρk (IsLocalRing.residue (OI v) a) = red a) (hAct : ActAt R i t PP φ e red)
    {Sb : Finset (FinPl D)} (hv : v ∈ Sb)
    (σ : Matrix (Fin D.R.r ⊕ Fin D.R.t) (Fin D.R.r) (Fv D.host.F v) → WO (Vc D i) (Wc D i))
    (hσ : ∀ X, IsHalf (cA D e) (σ X) ∧ coR R i φ (σ X) = X)
    (ℓ : (WO (Vc D i) (Wc D i) → ℂ) →ₗ[ℂ] ℂ) (hℓ : InvForm R.ψ (Vc D i) (Wc D i) e ℓ)
    (f : WO (Vc D i) (Wc D i) → ℂ) (hf : IsThetaFunO R.ψ (Vc D i) (Wc D i) f) (a' : Fin D.R.r → kP PP)
    (lift : GL (Fin D.R.r) (IsLocalRing.ResidueField (OI v)) → Matrix (Fin D.R.r) (Fin D.R.r) (OI v))
    (hlift : ∀ g, (lift g).map (IsLocalRing.residue (OI v)) =
      (g : Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (OI v))))
    (g : G) (hg : mirC R i ⟨PP, hPP⟩ a' false 1 g ≠ 0) :
    ∃ κ : GA D (Vc D i), IsLevelLift (Vc D i) (R.βV i) (R.datVt i t) (R.eG g) κ ∧ SuppIn Sb (Vc D i) κ ∧
      ∀ X, mirC R i ⟨PP, hPP⟩ a' false 1 g * (levChi (Vc D i) (R.βV i) (flagL (R.datVt i t)) κ)⁻¹ *
          ℓ (heisO R.ψ (Vc D i) (Wc D i) (σ X) (R.ωP i t (κ⁻¹, 1) f)) =
        ℓ (heisO R.ψ (Vc D i) (Wc D i) (σ ((Matrix.fromBlocks
          (lift (Matrix.GeneralLinearGroup.map ρk.symm.toRingHom (R.eG g ⟨PP, hPP⟩))) 0 0
          (1 : Matrix (Fin D.R.t) (Fin D.R.t) (OI v))).map (algebraMap (OI v) (Fv D.host.F v)) * X)) f) := by sorry
