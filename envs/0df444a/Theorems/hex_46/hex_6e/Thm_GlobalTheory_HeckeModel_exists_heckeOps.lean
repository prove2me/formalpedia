-- Prove2me | Theorems.hex_46.hex_6e.Thm_GlobalTheory_HeckeModel_exists_heckeOps
-- name    : GlobalTheory.HeckeModel.exists_heckeOps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:09.93664+00:00
-- url     : https://prove2.me/theorems/466ea3e0-00cf-57f5-90d0-6b59debd18c9
-- title:
--   Hecke Model: exists hecke Ops
-- statement:
--   The Hecke Model construction uses the exists hecke Ops property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeOnMemGoodPart.lean#L251-L350
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeOnMemGoodPart.lean#L251-L350

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_d4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RePosOfIsMultIP
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_3c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMultMapRightTranslateFiniteAdelicNormalizerStatement
import Definitions.hex_38.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsDCOfMemDoubleCoset
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_95.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfCharsStatement
import Definitions.hex_c9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomainStatement
import Definitions.hex_cb.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleCosetSumFundamentalDomainStatement
import Definitions.hex_bd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativeInnerProductModelStatement
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOnMemGoodPart
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Bridge Formalism.IndefR.Datum
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.HeckeModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}

theorem GlobalTheory.HeckeModel.exists_heckeOps {θ : InfFam D} {M : DSModel V S} {β : GL (Fin V.rank) (Lev.EAf D)}
    {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ} (hβ : IsBaseFrame V β Λ N)
    {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank} (hχ : ∀ k ∈ levG V β L, levChi V β L k = 1)
    {G : Type} [Group G] [Fintype G] (eG : G ≃* Formalism.L2.DIV.G0 L.Pg L.r) (c : G → ℂ)
    {μ : Measure (GA D V)} {𝓕 : Set (GA D V)} (hμ : μ.IsHaarMeasure) (hF : IsFundamentalDomain (GQ V) 𝓕 μ)
    {HM : HMod (MMap M)} (hM : HM.Is (goodPart θ M (levS V β L) (levChi V β L) (gaL V β L eG c)) (ipM M μ 𝓕))
    {I : Type} (pl : I → HeightOneSpectrum (𝓞 D.host.E)) (hs : ∀ i, ∃ e, IsIdemAt e (pl i))
    (hN : ∀ i, ((N : ℕ) : 𝓞 D.host.E) ∉ (pl i).asIdeal)
    (hoff : ∀ i PP, PP ∈ L.Pg ∨ PP ∈ L.Q → PP ≠ pl i ∧ ¬ IsConjPl PP (pl i)) :
    ∃ φ : I × ℕ → Module.End ℂ HM.H, (∀ a b, Commute (φ a) (φ b)) ∧ (∀ a, Commute (φ a) (LinearMap.adjoint (φ a))) ∧
      (∀ (P : Formalism.L2.DIV.LevelP L.Pg L.r ℂ) a,
        ((goodPart θ M (levS V β (withP L P)) (levChi V β (withP L P)) (gaL V β L eG c)).comap HM.e).map (φ a) ≤
          (goodPart θ M (levS V β (withP L P)) (levChi V β (withP L P)) (gaL V β L eG c)).comap HM.e) ∧
      ∀ i k, k ≤ V.rank → (∃ α A, IsHeckeAt V (pl i) k α ∧ IsDC (levG V β L) α⁻¹ A) ∧
        ∀ α A, IsHeckeAt V (pl i) k α → IsDC (levG V β L) α⁻¹ A → ∀ z, HM.e (φ (i, k) z) = heckeOn M A (HM.e z) := by sorry
