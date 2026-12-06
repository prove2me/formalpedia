-- Prove2me | Theorems.hex_28.hex_73.Thm_GlobalTheory_VanishNonEll_orbK_eq_zero_of_split
-- name    : GlobalTheory.VanishNonEll.orbK_eq_zero_of_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:38.069381+00:00
-- url     : https://prove2.me/theorems/2873df72-930d-50ab-8961-03c29a65606b
-- title:
--   Vanish Non Ell: orb K eq zero of split
-- statement:
--   The Vanish Non Ell construction uses the orb K eq zero of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralSimpleAlgebraEmbeddingsConjugate.lean#L198-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralSimpleAlgebraEmbeddingsConjugate.lean#L198-L221

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_d9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyAlgHomEqMapMinpoly
import Definitions.hex_21.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDvdPowOfAevalEqZero
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCharpolyNotSeparable
import Definitions.hex_67.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbKEqZeroOfCusp
import Definitions.hex_39.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolEqIdxRatio
import Definitions.hex_69.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicRealisationHolomorphicMap
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralSimpleAlgebraEmbeddingsConjugate
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.VanishNonEll
open GlobalTheory.BCT GlobalTheory.BCT.OrbProd GlobalTheory.LKCount GlobalTheory.LKCount.OrbKProd

theorem GlobalTheory.VanishNonEll.orbK_eq_zero_of_split {A : Type} [Group A] (k : Type) [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    [T2Space k] (n : ℕ) (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    (e : A ≃* GL (Fin n) k × H) (K : Subgroup A) (K₀ : Subgroup (GL (Fin n) k)) (K'' : Subgroup H)
    (h0o : IsOpen (K₀ : Set (GL (Fin n) k))) (h0c : IsCompact (K₀ : Set (GL (Fin n) k)))
    (h1o : IsOpen (K'' : Set H)) (h1c : IsCompact (K'' : Set H)) (hmap : K.map e.toMonoidHom = K₀.prod K'')
    (f₀ : GL (Fin n) k → ℂ) (f'' : H → ℂ) (F : A → ℂ) (hF : ∀ h, F h = f₀ (e h).1 * f'' (e h).2)
    (hbi : ∀ c ∈ K₀, ∀ c' ∈ K₀, ∀ g, f₀ (c * g * c') = f₀ g) (hf'' : ∀ c ∈ K'', ∀ z, f'' (c⁻¹ * z * c) = f'' z)
    (δ : A) (hs : ((e δ).1 : Matrix (Fin n) (Fin n) k).charpoly.Separable)
    (hv : ∀ s ∈ twCent (MonoidHom.id H) (e δ).2, GlobalTheory.LKCount.vol (twCent (MonoidHom.id H) (e δ).2 ⊓ K'')
      ((twCent (MonoidHom.id H) (e δ).2 ⊓ K'').map (MulAut.conj s).toMonoidHom) = 1)
    (h0 : orbK (MonoidHom.id _) K₀ (e δ).1 f₀ = 0) : orbK (MonoidHom.id A) K δ F = 0 := by sorry
