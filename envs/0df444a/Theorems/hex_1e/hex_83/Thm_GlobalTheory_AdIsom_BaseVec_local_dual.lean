-- Prove2me | Theorems.hex_1e.hex_83.Thm_GlobalTheory_AdIsom_BaseVec_local_dual
-- name    : GlobalTheory.AdIsom.BaseVec.local_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:42.02764+00:00
-- url     : https://prove2.me/theorems/1e83f074-0940-51b4-a68e-c8330cbfa465
-- title:
--   Base Vec: local dual
-- statement:
--   The Base Vec construction uses the local dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L18-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIsAdelicGlueVectorOfGlueBaseData.lean#L18-L81

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_19.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsAdelicGlueVectorOfGlueBaseData
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open GlobalTheory.StdFrames hiding OA
open GlobalTheory.IdemSupport (cP)
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.BaseVec
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.AdIsom.BaseVec.local_dual {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (O : Subring A) (σ : A →+* A)
    (hσσ : ∀ a, σ (σ a) = a) (hσ : ∀ a ∈ O, σ a ∈ O) (h : M → M → A)
    (hsl : ∀ a x y, h (a • x) y = a * h x y) (hsr : ∀ a x y, h x (a • y) = σ a * h x y)
    (hsub : ∀ x y y', h x (y - y') = h x y - h x y') (hc : ∀ x y, σ (h x y) = h y x) (N : Set M)
    (hbi : ∀ x, (∀ y, (∀ x' ∈ N, h x' y ∈ O) → h y x ∈ O) → x ∈ N)
    {e T Ti : A} (he : e ∈ O) (hee : e * e = e) (hT : T ∈ O) (hσT : σ T = T) (hTi : T * Ti = 1)
    (hu : ∀ a ∈ O, e * (Ti * a) ∉ O → ∃ b ∈ O, b * a = e) {f : M} (hf : e • f = f) (hTf : T • f ∈ N) (hfN : f ∉ N)
    (hN : ∀ y, σ e • y = y → (∀ x ∈ N, h x y ∈ O) → h f y ∈ O → y ∈ N) :
    ∃ g, σ e • g = g ∧ T • g ∈ N ∧ (∀ x ∈ N, h x g ∈ O) ∧ h f g = e * Ti ∧
      (∀ y, (∀ x ∈ N, h x y ∈ O) → ∃ a ∈ O, e • y - a • f ∈ N) ∧
      ∀ y, (∀ x ∈ N, h x y ∈ O) → ∃ a ∈ O, σ e • y - a • g ∈ N := by sorry
