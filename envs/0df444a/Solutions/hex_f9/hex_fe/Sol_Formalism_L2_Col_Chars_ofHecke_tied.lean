-- Prove2me | solution 1 for Formalism.L2.Col.Chars.ofHecke_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:55.774182+00:00
-- url     : https://prove2.me/submissions/cb716f96-ff0a-4575-9228-d07bf472f4cf

import Mathlib
import Definitions.hex_9a.hex_75.Def_Formalism_LocalToGlobal_Columns_BaseHost
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Theorems.hex_74.hex_9e.Thm_Formalism_L2_Col_exists_unit_of_image
import Theorems.hex_e3.hex_64.Thm_Formalism_L2_Col_twistedValue_ne_zero
import Theorems.hex_ea.hex_8b.Thm_Formalism_L2_Col_twistedValue_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module IntermediateField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Host Formalism.FrobeniusOrbits
variable {X : Fields} {Pr : Primes X} {R : Ranks}
namespace Formalism.L2.Col
namespace Chars
theorem _root_.solution {Ch : Chars X Pr R.m} {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ} {mu : Fin R.m → HChar X.E} {eta : HChar X.E}
    (h1 : ∀ j, IsMu0 Ch σ₀ (fun τ => (W.row τ).e j) j (mu j)) (h2 : ∀ j, (mu j).ValuesIn 0 σ₀) (h3 : IsEtaT X σ₀ eta)
    (h4 : eta.ValuesIn (1 / 2) σ₀) : (Ch.ofHecke σ₀ mu eta).Tied σ₀ (fun j τ => (W.row τ).e j) mu eta where
  mu0 := fun j => ⟨(h1 j).unitary, (h1 j).triv, (h1 j).inf, (h1 j).unr, (h1 j).tame, (h1 j).atg⟩
  muVal := fun j v hv => by
    have hex : ∃ y : X.Kˣ, σ₀ (y : X.K) = (((mu j).val v : ℂˣ) : ℂ) := by
      refine exists_unit_of_image (Units.ne_zero _) ?_
      rw [← twistedValue_zero]
      exact h2 j v ((h1 j).unr v hv)
    have e : (Ch.ofHecke σ₀ mu eta).muVal j v = hex.choose := dif_pos hex
    rw [e]
    exact hex.choose_spec
  etaT := h3
  etaVal := fun v => by
    have hex : ∃ y : X.Kˣ, σ₀ (y : X.K) = eta.valTw (1 / 2) v :=
      exists_unit_of_image (twistedValue_ne_zero eta _ v) (h4 v (h3.unr v))
    have e : (Ch.ofHecke σ₀ mu eta).etaVal v = hex.choose := dif_pos hex
    rw [e]
    exact hex.choose_spec
end Chars
end Formalism.L2.Col
