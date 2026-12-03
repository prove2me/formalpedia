-- Prove2me | solution 1 for GL2QFT.Circuits.shorDlog_cleanRecovery_compile
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T22:20:23.30252+00:00
-- url     : https://prove2.me/submissions/31dc07e5-6c5c-4dda-9626-671b27b95ac4

import Theorems.hex_81.hex_a2.Thm_GL2QFT_Circuits_shorDlog_cleanCompile_action
import Theorems.hex_16.hex_56.Thm_GL2QFT_Circuits_shorDlog_cleanCompile_printer
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open ShorCleanSemanticsRL ShorCleanCodesRL

theorem solution
    {P : FieldData→Prop} {X : FieldData→Type} [∀ D,Fintype (X D)]
    {mX W : FieldData→ℕ} (cx : ∀ D,X D→Qubits (mX D))
    (_hcx : ∀ D,P D→Function.Injective (cx D))
    (hfW : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→f D.encData=encNat (W D))
    (hfmX : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→f D.encData=encNat (mX D))
    (hWbnd : ∃ c : ℕ,∀ D,P D→W D ≤ c*(Nat.log 2 D.q+2)^c)
    (hmXbnd : ∃ c : ℕ,∀ D,P D→mX D ≤ c*(Nat.log 2 D.q+2)^c)
    (w : FieldData→ℕ→ℕ) (c : ∀ D k,List (Instr (w D k)))
    (u : ∀ D k,EuclideanSpace ℂ (Qubits (w D k)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits (w D k)))
    (hw : ∀ D,P D→∀ k,mX D ≤ w D k ∧ W D ≤ w D k)
    (hu : ∀ D,P D→∀ k v,u D k v=act (circUnitary (c D k)) v)
    (hf : ∃ f : Str→Str,PolyTimeComputable f ∧ ∀ D,P D→∀ k,
      f (D.encData++encNat k)=encNat (w D k)++encLayer (c D k))
    (hlen : ∃ a : ℕ,∀ D,P D→∀ k,(c D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) :
    ∃ (C : ∀ D k,List (Instr (mX D+(W D+w D k)))) (f : Str→Str) (a : ℕ),
      PolyTimeComputable f ∧
      (∀ D,P D→∀ k,f (D.encData++encNat k)=encNat (mX D+(W D+w D k))++encLayer (C D k)) ∧
      (∀ D,P D→∀ k,(C D k).length ≤ a*(Nat.log 2 D.q+k+2)^a) ∧
      (∀ D (hD : P D) (k : ℕ) (ψ : EuclideanSpace ℂ (X D)),
        act (circUnitary (C D k)) (embedVec (fun x=>padTo (mX D+(W D+w D k)) (cx D x)) ψ)=
          push (nativeCode (cx D)) (ShorCleanSemanticsRL.controlled ψ
            (fun x=>clean (u D k) (readOut (hw D hD k).2) (padTo (w D k) (cx D x))))) := by
  obtain ⟨f, a, hpt, hpr, hlen'⟩ :=
    GL2QFT.Circuits.shorDlog_cleanCompile_printer hfW hfmX hWbnd hmXbnd w c hw hf hlen
  refine ⟨fun D k => ShorCleanCompile.cleanCircuit (mX D) (W D) (c D k), f, a, hpt, hpr, hlen', ?_⟩
  intro D hD k ψ
  exact GL2QFT.Circuits.shorDlog_cleanCompile_action (cx D) (c D k) (u D k)
    (hw D hD k).1 (hw D hD k).2 (hu D hD k) ψ
