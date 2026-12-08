-- Prove2me | Theorems.hex_44.hex_6b.Thm_GlobalTheory_Mem_Col2_UpChart_deco_up
-- name    : GlobalTheory.Mem.Col2.UpChart.deco_up
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T03:20:19.728958+00:00
-- url     : https://prove2.me/theorems/446bc02b-d482-50fa-a81d-ada479edc992
-- title:
--   Up Chart: deco up
-- statement:
--   The Up Chart construction uses the deco up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvSmulMem.lean#L86-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InvSmulMem.lean#L86-L129

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_b7.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StepZeroTwistReferenceTupleEqId
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_ae.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeNotMemOfMemQE
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_03.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NarrowJetMoments
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfRationalUnitaryAdelicMul
import Definitions.hex_ea.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetFramesInvariantRationalUnitary
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_f6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcPrVEqOneOfAdAt
import Definitions.hex_cb.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpKeepsChart
import Definitions.hex_29.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNotMemConjMem
import Definitions.hex_83.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLOneEqDual
import Definitions.hex_2c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvMapMulMapMulCancelComplexEmbedding
import Definitions.hex_88.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepGamMemUJ
import Definitions.hex_08.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CosetInMvUp
import Definitions.hex_1f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InvSmulMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_d1.hex_23.Thm_GlobalTheory_LvT_StartTie_ForgetsFrames_up

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.UpChart
open Formalism.HermitianLatticesTheory (localization₂ gmap dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem GlobalTheory.Mem.Col2.UpChart.deco_up {d d' : Deco E n ST SG} (hd : d.Ok) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E} (hq : q ∈ P.1.asIdeal)
    (hq2 : q ∉ P.1.asIdeal ^ 2) {x₀ : Sp E n} (hx₀ : x₀ ∈ d.N) (hf : d.f P x₀ = 1) {γ : Sp E n ≃ₗ[E] Sp E n} (hγ : γ ∈ UF E n)
    {h : GLG E n SG} (hact : d'.act γ h = d.up P q x₀) {z : Sp E n} (hz : z - x₀ ∈ P.1.asIdeal • dual (hStd E n) d.L) :
    localization₂ P.1.asIdeal (gmap γ d'.L) = localization₂ P.1.asIdeal (dual (hStd E n) d.L) ∧
    localization₂ P.1.asIdeal (gmap γ (dual (hStd E n) d'.L)) =
      localization₂ P.1.asIdeal (dual (hStd E n) d.L ⊔ Submodule.span (𝓞 E) {(algebraMap (𝓞 E) E q)⁻¹ • z}) ∧
    ∀ x x₁ x₂, x₁ ∈ d'.N → x - x₁ ∈ P.1.asIdeal • dual (hStd E n) d'.L → x₂ ∈ d.N →
      q • γ x - x₂ ∈ P.1.asIdeal • dual (hStd E n) d.L → d'.f P x₁ = d.f P x₂ := by sorry
