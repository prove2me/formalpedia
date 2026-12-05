-- Prove2me | solution 1 for GlobalTheory.StabRef.map_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:19:20.709479+00:00
-- url     : https://prove2.me/submissions/a2b90c98-afba-43c6-b388-2751ead4f253

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_5e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FreeN
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Theorems.hex_cf.hex_91.Thm_GlobalTheory_StabRef_apply_sum
import Theorems.hex_b1.hex_e6.Thm_GlobalTheory_StabRef_intAt_sum
import Theorems.hex_ae.hex_28.Thm_GlobalTheory_StabRef_mem_sclLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.StabRef
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
theorem solution (hq0 : (q : E) ≠ 0) {n c : ℕ} (κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c))
    (hκ : ∀ l l' : Fin (n + c),
      IntAt P (κ (Pi.single l' 1) l * (q : E) ^ (LocE.scE n (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) l.1)))
    {v : Sp E (n + c)} (hv : v ∈ LocE.lamY P q n c (fun i => i + 1)) : κ v ∈ LocE.lamY P q n c (fun i => i + 1) := by
  unfold LocE.lamY at hv ⊢
  rw [mem_sclLat] at hv ⊢
  intro l
  rw [apply_sum κ v l, Finset.mul_sum]
  refine intAt_sum _ _ fun l' _ => ?_
  have e : ((q : E) ^ LocE.scE n (fun i => i + 1) l.1)⁻¹ * (κ (Pi.single l' 1) l * v l') =
      (κ (Pi.single l' 1) l * (q : E) ^ (LocE.scE n (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) l.1)) *
        (((q : E) ^ LocE.scE n (fun i => i + 1) l'.1)⁻¹ * v l') := by
    rw [zpow_sub₀ hq0]
    have h1 : (q : E) ^ LocE.scE n (fun i => i + 1) l'.1 ≠ 0 := zpow_ne_zero _ hq0
    field_simp
  rw [e]
  exact (hκ l l').mul (hv l')
