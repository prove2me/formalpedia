-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_evS_e0F_fb59a23d5bba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T07:17:59.725567+00:00
-- url     : https://prove2.me/submissions/53c546f3-6cb4-46fc-b8f9-b0ddca79a649

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
import Theorems.hex_f6.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__NZ_monicOf_eq_iff_3e19d0918942
import Theorems.hex_7a.hex_92.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum__e7dfe91ae01d
import Theorems.hex_90.hex_27.Thm_Formalism_CyclotomicNorms_Sqf_monicOf_coeffs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable (K : Type) [Field K] [CharZero K]
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)
omit [CharZero K]
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {what₂ : Rows.Data R} (N : NData R H what₂)
    (es : ∀ k, (ZMod (H.g k))[X] → MonoidAlgebra K (GL (Fin R.r) (ZMod (H.g k))))
    (ψ : ∀ kv : Ix N, GL (Fin R.r) (ZMod (H.g kv.1)) → K) (f : ∀ k, N.PlG k → (ZMod (H.g k))[X]) (hf : GoodT N f)
    (hδ : ∀ (kv : Ix N) (p : (ZMod (H.g kv.1))[X]), evS (ψ kv) (es kv.1 p) = if p = f kv.1 kv.2 then 1 else 0) :
    evS (fun g : G0g N => ∏ kv, ψ kv (g kv)) (e0F N es) = 1 := by
  have hm : ∀ k v, Formalism.CyclotomicNorms.monicOf (fun i : Fin R.r => (f k v).coeff i) = f k v := fun k v =>
    Formalism.CyclotomicNorms.Sqf.monicOf_coeffs _ ((hf k).1.1 v).1 ((hf k).1.1 v).2.1
  have hb : GoodT N (fun k v => Formalism.CyclotomicNorms.monicOf (fun i : Fin R.r => (f k v).coeff i)) := by
    have : (fun k v => Formalism.CyclotomicNorms.monicOf (fun i : Fin R.r => (f k v).coeff i)) = f :=
      funext fun k => funext fun v => hm k v
    rw [this]; exact hf
  have hd1 : ∀ kv : Ix N, evS (ψ kv) (es kv.1 (Formalism.CyclotomicNorms.monicOf fun i : Fin R.r => (f kv.1 kv.2).coeff i)) = 1 :=
    fun kv => by rw [hδ, if_pos (hm _ _)]
  have hd0 : ∀ (kv : Ix N) (a : Fin R.r → ZMod (H.g kv.1)), a ≠ (fun i : Fin R.r => (f kv.1 kv.2).coeff i) →
      evS (ψ kv) (es kv.1 (Formalism.CyclotomicNorms.monicOf a)) = 0 := fun kv a e => by
    rw [hδ, if_neg (fun e' => e ((monicOf_eq_iff H _ ((hf kv.1).1.1 kv.2).1 ((hf kv.1).1.1 kv.2).2.1 a).mp e'))]
  exact evS_eSum' (I := Ix N) (G := fun kv => GL (Fin R.r) (ZMod (H.g kv.1)))
    (L := fun kv => Fin R.r → ZMod (H.g kv.1)) (fun kv a => es kv.1 (Formalism.CyclotomicNorms.monicOf a))
    (fun a => GoodT N fun k v => Formalism.CyclotomicNorms.monicOf (a ⟨k, v⟩)) ψ
    (fun kv => fun i : Fin R.r => (f kv.1 kv.2).coeff i) hb hd1 hd0
end Formalism.BasicNotions.Examples₂.NZ
