-- Prove2me | solution 1 for GlobalTheory.LocMod.DblInhab.eventually_isUnram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T02:27:07.678227+00:00
-- url     : https://prove2.me/submissions/7cad2b2c-1084-4ee9-ada2-f58c8a2b0411

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_e9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsInjectiveModel
import Definitions.hex_af.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSingleAt
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_31.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InfinitelyManySplitPlacesStatement
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAllStatement
import Definitions.hex_f5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceIdempotentActsOnSupportedAndOffStatement
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsSymmetricPositionLevel
import Definitions.hex_ec.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDoubleStep
import Theorems.hex_40.hex_0e.Thm_GlobalTheory_LocMod_DblInhab_sec_one
import Theorems.hex_df.hex_b7.Thm_GlobalTheory_LocMod_DblInhab_sec_mem_intAt
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a5.Thm_GlobalTheory_CharFin_char_finUnit_finite_order
import Theorems.hex_3b.hex_26.Thm_GlobalTheory_FinPl_AeUnit_eventually_incA_mul_mem_intAt
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SeeSaw ValuativeRel
open GlobalTheory.LocMod Filter
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.DblInhab
namespace GlobalTheory.LocMod.DblInhab
theorem _root_.solution (D : D7) (χ : (AE D)ˣ →* Circle) (hχ : Continuous χ) : ∀ᶠ v : GlobalTheory.FinPl.Pl D in cofinite,
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (q : GlobalTheory.FinPl.SplitPt D k),
      q.v = v → ∀ μ, (ofSplit q).IsComp χ μ → IsUnram μ := by
  obtain ⟨N, hN, hker, -⟩ := GlobalTheory.CharFin.char_finUnit_finite_order D χ hχ
  filter_upwards [GlobalTheory.FinPl.AeUnit.eventually_incA_mul_mem_intAt D (N : D.host.E)⁻¹] with v hv k _ _ _ _ q hq μ hμ x hx
  subst hq
  have key : ∀ y : k, valuation k y ≤ 1 → infPart D (q.sec y + (1 - q.e)) = 1 ∧ finPart D (q.sec y + (1 - q.e)) ∈ intAE D ∧
      ∃ z ∈ intAE D, finPart D (q.sec y + (1 - q.e)) - 1 = N • z := fun y hy => by
    have hy' := (sec_mem_intAt q (y - 1)).2 ((Valuation.map_sub _ _ _).trans (max_le hy (map_one _).le))
    have e : q.sec y + (1 - q.e) = q.sec (y - 1) + 1 := by rw [map_sub, sec_one]; ring
    have hi : infPart D (q.sec (y - 1)) = 0 := hy'.1.1
    rw [e, RingHom.map_add, RingHom.map_add, RingHom.map_one, RingHom.map_one, hi, zero_add, add_sub_cancel_right]
    refine ⟨rfl, add_mem hy'.2 (GlobalTheory.HeckeConj.one_mem_intAE D), _, (hv _ hy').2, ?_⟩
    have e' : q.sec (y - 1) = N • (incA D (N : D.host.E)⁻¹ * q.sec (y - 1)) := by
      rw [nsmul_eq_mul, ← mul_assoc, ← map_natCast (incA D), ← RingHom.map_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN.ne'), RingHom.map_one, one_mul]
    exact (congrArg (finPart D) e').trans ((finPart D).toAddMonoidHom.map_nsmul _ _)
  have hx' : valuation k ((x⁻¹ : kˣ) : k) ≤ 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one]
  have h1 : χ (GlobalTheory.LocChar.unitsHom (ofSplit q) x) = 1 :=
    hker _ ⟨(key _ hx.le).1, (key _ hx.le).2.1, (key _ hx').2.1⟩ (key _ hx.le).2.2
  have h2 := hμ x (GlobalTheory.LocChar.unitsHom (ofSplit q) x) rfl
  rw [h1, Circle.coe_one] at h2
  exact Units.ext h2
end GlobalTheory.LocMod.DblInhab
