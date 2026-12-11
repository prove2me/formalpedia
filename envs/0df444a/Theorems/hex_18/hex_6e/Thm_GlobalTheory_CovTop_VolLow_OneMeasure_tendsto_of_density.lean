-- Prove2me | Theorems.hex_18.hex_6e.Thm_GlobalTheory_CovTop_VolLow_OneMeasure_tendsto_of_density
-- name    : GlobalTheory.CovTop.VolLow.OneMeasure.tendsto_of_density
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T22:22:40.003432+00:00
-- url     : https://prove2.me/theorems/186ed252-9abe-5053-b4b0-0538fac5570f
-- title:
--   One Measure: tendsto of density
-- statement:
--   The One Measure construction uses the tendsto of density property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeMeasureUnitaryDetOneFactorNearIdentity.lean#L27-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeMeasureUnitaryDetOneFactorNearIdentity.lean#L27-L53

import Mathlib
import Definitions.hex_cd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PermMMulTranspose
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Definitions.hex_a5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceConjMemArithmeticGroup
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_dc.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyCompactSecondCountableBorelCountable
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_97.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureDetOneFactorNearIdentityLe
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_97.hex_7c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_HaarDensityNeZero
import Definitions.hex_31.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMeasureUnitaryDetOneFactorNearIdentity
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.CovTop.VolUp
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.VolLow GlobalTheory.CovTop.VolLow.OneMeasure
open Filter Topology
open scoped Matrix.Norms.Operator

theorem GlobalTheory.CovTop.VolLow.OneMeasure.tendsto_of_density {p q : ℕ} (m : Measure (UpqT p q)) (hH : m.IsHaarMeasure) (lam : Measure (lieU p q))
    (hlam : lam.IsAddHaarMeasure) (c : ℝ≥0∞)
    (ht : Tendsto (fun r : ℝ => m {g | ∃ X ∈ ballU p q r, UpqT.mat g =
      NormedSpace.exp (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)} / lam (ballU p q r)) (𝓝[>] 0) (𝓝 c))
    (S : ℝ → Set (lieU p q)) (hm : ∀ r, MeasurableSet (S r))
    (hS : ∀ δ > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), S r ⊆ ballU p q δ)
    (h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), lam (S r) ≠ 0) :
    Tendsto (fun r : ℝ => m {g | ∃ X ∈ S r, UpqT.mat g =
      NormedSpace.exp (X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)} / lam (S r)) (𝓝[>] 0) (𝓝 c) := by sorry
