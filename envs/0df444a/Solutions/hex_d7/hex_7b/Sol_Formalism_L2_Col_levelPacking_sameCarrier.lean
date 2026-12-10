-- Prove2me | solution 1 for Formalism.L2.Col.levelPacking_sameCarrier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T10:18:29.874113+00:00
-- url     : https://prove2.me/submissions/7d488f8f-88a7-4c82-aff2-5e9435080b07

import Definitions.hex_86.hex_a6.Def_Formalism_LocalToGlobal_Columns_TiedXp
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
import Definitions.hex_ab.hex_ca.Def_Formalism_LocalToGlobal_Columns_LevPackPSameCar
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_1b.hex_26.Thm_Formalism_L2_Col_th_sameCar_refl
import Theorems.hex_d7.hex_4c.Thm_Formalism_L2_Forms_reL_rfl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (s : DecoCl n (∅ : Finset (Pl X.E)) Pr.vGs Λ.grp → DecoSet X.E n (∅ : Finset (Pl X.E)) Pr.vGs)
namespace Formalism.L2.Col
theorem _root_.solution (hS : DecoPtSurj hc n (∅ : Finset (Pl X.E)) Pr.vGs) (hs : ∀ c, decoCls n ∅ Pr.vGs Λ.grp (s c) = c)
    (H : HCrdP X n fun c => (s c).1.N) (Q : StepCrd Pr σ₀ n fun c => (s c).1.N) :
    Formalism.L2.Forms.SameCar H.hn H.l0 (clsPG hc σ₀ Λ s hS hs Q).lev.Lb
      (levPackP hc hPr σ₀ Λ s hS hs H).Uloc (clsPG hc σ₀ Λ s hS hs Q).lev.Uloc
      (levPackP hc hPr σ₀ Λ s hS hs H).U (clsPG hc σ₀ Λ s hS hs Q).lev.U
      (fun c => ((levPackP hc hPr σ₀ Λ s hS hs H).cls.y c).1) (fun c => ((clsPG hc σ₀ Λ s hS hs Q).y c).1)
      (fun c t => ((levPackP hc hPr σ₀ Λ s hS hs H).cls.stabI c t).1)
      (fun c t => ((clsPG hc σ₀ Λ s hS hs Q).stabI c t).1) := by
  obtain ⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Q
  obtain ⟨n', hn, J, rfl, l0, hl0, lat, hlat⟩ := H
  subst hn
  obtain rfl : l0 = baseLb X.E n' (∅ : Finset (Pl X.E)) := hl0.trans (Formalism.L2.Forms.reL_rfl _)
  obtain rfl : lat = fun c => (s c).1.N := funext fun c => (hlat c).trans (Formalism.L2.Forms.reL_rfl _)
  exact th_sameCar_refl _ _ _ _ _
end Formalism.L2.Col
