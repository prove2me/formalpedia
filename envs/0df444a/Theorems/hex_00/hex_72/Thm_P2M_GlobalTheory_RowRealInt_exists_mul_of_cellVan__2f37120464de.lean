-- Prove2me | Theorems.hex_00.hex_72.Thm_P2M_GlobalTheory_RowRealInt_exists_mul_of_cellVan__2f37120464de
-- name    : P2M_GlobalTheory_RowRealInt_exists_mul_of_cellVan__2f37120464de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:33:02.363002+00:00
-- url     : https://prove2.me/theorems/00726212-394d-5b23-8d5d-2c3a383af806
-- title:
--   P2 M Global Theory Row Real Int exists mul of cell Van  2f37120464de: P2 M Global Theory Row Real Int exists mul of cell Van  2f37120464de
-- statement:
--   The P2 M Global Theory Row Real Int exists mul of cell Van  2f37120464de construction uses the P2 M Global Theory Row Real Int exists mul of cell Van  2f37120464de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastRowRealIteratedIntegralEqConstMulFinite.lean#L93-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LastRowRealIteratedIntegralEqConstMulFinite.lean#L93-L138

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatIntegrableAaVacOfConductor
import Definitions.hex_cb.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemValuationEq
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastRowRealIteratedIntegralEqConstMulFinite
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowRealInt

theorem P2M_GlobalTheory_RowRealInt_exists_mul_of_cellVan__2f37120464de (hV : CellVan) {ι : Type} [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)]
    [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, T2Space (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (A B R K : ∀ i, Subgroup (H i)) (l : List ι) (hl : l.Nodup)
    (hS : ∀ i ∈ l, Split (A i) (B i) (R i) (K i))
    (ρ : ∀ i, Measure (R i)) (μ : ∀ i, Measure (H i)) (ρ' : ∀ i, Measure ((R i).subgroupOf (B i))) (μ' : ∀ i, Measure (B i))
    (hH : ∀ i ∈ l, (ρ i).IsHaarMeasure ∧ (μ i).IsHaarMeasure ∧ (ρ' i).IsHaarMeasure ∧ (μ' i).IsHaarMeasure)
    {T N V : Type*} {X : T → Type} {Ta Pd Y : T → Type*} (F : ∀ t, N → Ta t → Prop) (Is : T → V → Prop)
    (Ok : ∀ t, N → X t → V → Prop) (Ok' : ∀ t, N → X t → Pd t → Prop) (S : ∀ t, N → Set (X t)) (fin : ∀ t a, (S t a).Finite)
    (b : ∀ t, X t → ∀ i, H i) (w : ∀ t, X t → ℂ) (q : ∀ t, N → Ta t → ∀ M, Is t M → Y t → (∀ i, H i) → ℂ)
    (L : ∀ t, N → Ta t → V → Y t → ℂ) (g : ∀ t, N → X t → V → Pd t → Y t → ℂ) (u : T → ℂ)
    (h1 : ∀ t β, (∀ i, i ∉ l → b t β i = 1) ∧ ∃ hb : ∀ i, b t β i ∈ B i,
        w t β = (l.map fun i => cellWt (ρ' i) (μ' i) ((K i).subgroupOf (B i)) ⟨b t β i, hb i⟩).prod)
    (h2 : ∀ t β β', InCells A R K l (b t β) (b t β') → β = β')
    (h3 : ∀ t a τ, F t a τ → ∀ M hM y, BiInv R K l (q t a τ M hM y))
    (h4 : ∀ t a τ, F t a τ → ∀ M hM y h, (∀ i, i ∉ l → h i = 1) → q t a τ M hM y h ≠ 0 →
      ∃ β ∈ S t a, InCells A R K l (b t β) h)
    (h5 : ∀ t a τ, F t a τ → ∀ M hM y, NIter ρ μ (q t a τ M hM y) l 1 (L t a τ M y))
    (h6 : ∀ p : ∀ i, H i, (∀ i, p i ∈ A i) → (∀ i, i ∉ l → p i = 1) →
      ∃ e : ℂ, ∀ t a τ, F t a τ → ∀ M hM, ∀ β ∈ S t a, ∀ M' τ', Ok t a β M' → Ok' t a β τ' → ∀ y,
        w t β * q t a τ M hM y (p * b t β) = e * (u t * g t a β M' τ' y)) :
    ∃ c : ℂ, ∀ t a τ, F t a τ → ∀ M, Is t M → ∀ (Mβ : X t → V) (τβ : X t → Pd t),
      (∀ β ∈ S t a, Ok t a β (Mβ β) ∧ Ok' t a β (τβ β)) → ∀ y,
        L t a τ M y = c * (u t * ∑ β ∈ (fin t a).toFinset, g t a β (Mβ β) (τβ β) y) := by sorry

alias «GlobalTheory».«RowRealInt».«exists_mul_of_cellVan'» := P2M_GlobalTheory_RowRealInt_exists_mul_of_cellVan__2f37120464de
