-- Prove2me | Theorems.hex_30.hex_aa.Thm_GlobalTheory_LatCoef_coef_of_local_vacuum
-- name    : GlobalTheory.LatCoef.coef_of_local_vacuum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:48:17.671629+00:00
-- url     : https://prove2.me/theorems/30aa7068-a925-5733-8460-8010d2b21375
-- title:
--   Lat Coef: coef of local vacuum
-- statement:
--   The Lat Coef construction uses the coef of local vacuum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilLatticeIntertwinerCoefficientAtPlace.lean#L104-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilLatticeIntertwinerCoefficientAtPlace.lean#L104-L151

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_23.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFinWeil
import Definitions.hex_2c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InertPlaceStabilizersFixWeilLatticeVacuum
import Definitions.hex_9d.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaInnerProductHermitian
import Definitions.hex_0a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeIntertwinerCoefficientAtPlace
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LatCoef
open GlobalTheory.SplitScalar GlobalTheory.FinWeil GlobalTheory.WeilParts GlobalTheory.FinWeilO
variable {R X M : Type} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup M] [Module ℂ M]
  {σ : R →+* R} {w : R} {γ : X → X → ℂ} {W : X → M →ₗ[ℂ] M}

theorem GlobalTheory.LatCoef.coef_of_local_vacuum (h : IsHeis σ w γ W) (lam : ℕ →* ℂ) (A : Submodule R X) (hA : SelfDual γ A)
    (hspan : Submodule.span ℂ {m : M | ∃ x e, Fixes W A e ∧ m = W x e} = ⊤) (φ : X →ₗ[R] X)
    (hB : SelfDual γ (A.map φ)) (hi : idx A (A.map φ) ≠ 0) (T : M →ₗ[ℂ] M) (hT : ∀ x v, T (W x v) = W (φ x) (T v))
    (hTe : ∀ e, Fixes W A e → T e = normOp lam W A (A.map φ) e) (P : X →ₗ[R] X) (hP : ∀ x y, γ (P x) y = γ x (P y))
    (hPA : ∀ a ∈ A, P a ∈ A) (hPP : ∀ x, P (P x) = P x) (hφ : ∀ x, φ (x - P x) = x - P x)
    (hφP : ∀ x, φ (P x) = P (φ x)) (ℓ : M →ₗ[ℂ] ℂ) (hℓ : ∀ a ∈ A, ∀ g, ℓ (W (P a) g) = ℓ g) (m : M)
    (hm : ∀ a ∈ A, W (P a) m = m) : ℓ (T m) = (lam (idx A (A.map φ)))⁻¹ * ℓ m := by sorry
