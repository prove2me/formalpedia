-- Prove2me | solution 1 for GlobalTheory.DictMove.induces_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:52:57.740136+00:00
-- url     : https://prove2.me/submissions/48b07d0a-a87d-405e-b24e-9d529a1d78f8

import Mathlib
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelActionMemCuspForms
import Definitions.hex_63.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIsometryTriangularPeriodsOfFramePointMove
import Definitions.hex_79.hex_de.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MarkedIsometryHalf
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PointExpEqOfIsometry
import Definitions.hex_1e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArithmeticCMKnownTheoremsProof
import Definitions.hex_a1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CongruenceActionMemFrameOrbit
import Definitions.hex_42.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEqNsmulOfDvdPairing
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemGroupOfCongruent
import Definitions.hex_ca.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SplitOffBadOfSuppSplitOff
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelGroupActionEqZeroOfNoLift
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCharacterEmbeddingCompat
import Definitions.hex_fd.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationLiftEqLevelMoveUnitConst
import Theorems.hex_b8.hex_b4.Thm_GlobalTheory_DictMove_latGHat_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_58.hex_ee.Thm_GlobalTheory_MarkCoset_latG_spec
import Theorems.hex_b9.hex_16.Thm_GlobalTheory_MarkCoset_level_latGHat
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_ProjComm_isLift_inv
import Theorems.hex_24.hex_92.Thm_GlobalTheory_ProjComm_isLift_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DictMove
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV
  Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {β : GL (Fin V.rank) (Lev.EAf D)}
  {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {L : LevDat D.host.E ℂ V.rank}
namespace GlobalTheory.DictMove
theorem _root_.solution {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H}
    {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)} (hio : LatEmb V io)
    {s : Dw.La →ₗ[𝓞 D.host.E] Dw.La} (hβ : IsSDFrame V β Λ 1)
    (hK : ∀ k, Lev.IsLevelLift V β L 1 k →
      ∀ z ∈ Formalism.L2.Pj.latHat V, ∃ y ∈ Formalism.L2.Pj.latHat V, (finHom V k).1.mulVec z - z = l.M • y)
    {g : G0 L.Pg L.r} {k₀ k : GA D V} (hk₀ : Lev.IsLevelLift V β L g k₀) (hk : Lev.IsLevelLift V β L g k)
    (hs : ∀ a ∈ Mfr l • (⊤ : Submodule (𝓞 D.host.E) Dw.La), ∃ w ∈ latGHat V 1,
      finVec V (io (s a)) - (finHom V k₀).1.mulVec (finVec V (io a)) = l.M • w) : Induces V l io s k := by
  refine ⟨hk.1, latGHat_eq hβ hk, fun a ha => ?_⟩
  have h1 := GlobalTheory.ProjComm.isLift_mul (GlobalTheory.ProjComm.isLift_inv hk₀) hk
  rw [inv_mul_cancel] at h1
  have hmem : finVec V (io a) ∈ latGHat V 1 :=
    ((GlobalTheory.MarkCoset.latG_spec D V 1).1 _).1 (hio.2 ▸ LinearMap.mem_range_self io a)
  obtain ⟨y, hy, e₁⟩ := GlobalTheory.MarkCoset.level_latGHat V l.M _ (hK _ h1) _ hmem
  obtain ⟨w, hw, e₂⟩ := hs a ha
  have hy' : (finHom V k₀).1 *ᵥ y ∈ latGHat V 1 :=
    latGHat_eq hβ hk₀ ▸ ((GlobalTheory.MarkCoset.latG_spec D V k₀).2 _).2 ⟨y, hy, rfl⟩
  refine ⟨_, sub_mem hy' hw, ?_⟩
  have e₃ : (finHom V k).1 = (finHom V k₀).1 * (finHom V (k₀⁻¹ * k)).1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel_left]
  have e₄ : (finHom V k₀).1 *ᵥ (l.M • y) = l.M • (finHom V k₀).1 *ᵥ y :=
    map_nsmul (finHom V k₀).1.mulVecLin.toAddMonoidHom l.M y
  rw [e₃, ← Matrix.mulVec_mulVec, e₁, Matrix.mulVec_add, e₄, nsmul_sub, ← e₂]
  abel
end GlobalTheory.DictMove
