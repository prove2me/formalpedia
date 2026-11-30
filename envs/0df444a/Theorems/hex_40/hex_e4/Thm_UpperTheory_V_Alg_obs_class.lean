-- Prove2me | Theorems.hex_40.hex_e4.Thm_UpperTheory_V_Alg_obs_class
-- name    : UpperTheory.V.Alg.obs_class
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:42:52.411374+00:00
-- url     : https://prove2.me/theorems/40e4186c-e70e-5938-bd84-9a990795b239
-- title:
--   Alg: obs class
-- statement:
--   The Alg construction uses the obs class property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ObsClass.lean#L94-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/ObsClass.lean#L94-L261

import Definitions.hex_73.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_FramedTwoCoboundaries
import Definitions.hex_c7.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhGroup
import Definitions.hex_2c.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HomogSpan
import Definitions.hex_f1.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_HhSection
import Definitions.hex_2a.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_LocGradedTop
import Definitions.hex_6b.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_KerCoef
import Definitions.hex_8a.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsCocycle
import Definitions.hex_c4.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsCorrect
import Definitions.hex_cc.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ObsClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg

theorem UpperTheory.V.Alg.obs_class :
    ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] (ι X : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (w : ι → X) (Φ : FormData O w), IsUnit (2 : O) → ∀ (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] (rbar : Γ →* Matrix ι ι (ResidueField O)) (r0 : Lift O rbar O) (hbar : Φ.Normalises rbar), Φ.Normalises r0.hom → ∀ (F : Frame Γ) (L : ∀ q, Cond O (rbar.comp (F.ψ q))), (∀ q, ∀ n ∈ F.N q, rbar (F.ψ q n) = 1) → (∀ q, Φ.IsLocCond (r0.hom.comp (F.ψ q)) (F.N q) (L q)) → (∀ q, L q O (r0.comap (F.ψ q) (F.hψ q))) →
      ∀ (B : Type) [CommRing B] [Algebra O B] [IsCO O B] (ρ : ∀ v, Lift O (rbar.comp (F.φ v)) B), (∀ v, Φ.InH (r0.hom.comp (F.φ v)) B (ρ v)) → ∀ (A : Type) [CommRing A] [Algebra O A] [IsCO O A] (R : Type) [CommRing R] [Algebra O R] [IsCO O R] (p : A →ₐ[O] R), Function.Surjective p → maximalIdeal A * RingHom.ker p = ⊥ → ∀ (W : WPres O X A), (∀ s, W.z s ∈ maximalIdeal A) →
      ∀ (κ : Type) [Fintype κ] (ε : κ → A) (wf : κ → X), (∀ u, ε u ∈ W.part (wf u)) → RingHom.ker p = Ideal.span (Set.range ε) → (∀ c : κ → O, ∑ u, c u • ε u = 0 → ∀ u, c u ∈ maximalIdeal O) →
      ∀ (i : B →ₐ[O] A) (r : Lift O rbar R) (α : F.T → Matrix ι ι R), IsFramed Φ r0.hom F L ρ (p.comp i) r α →
      (∀ v s a b, i ((ρ v).hom s a b) ∈ W.part (w a - w b)) → (∀ s a b, r.hom s a b ∈ (W.part (w a - w b)).map p.toLinearMap) → (∀ v a b, α v a b ∈ (W.part (w a - w b)).map p.toLinearMap) →
      ∃ o : ∀ j, {u // wf u = j} → F.Ob (FormData.adRep hbar j), ∀ (j : X) [Fintype {u // wf u = j}] (c : {u // wf u = j} → O), ∑ u, residue O (c u) • o j u = 0 →
        ∀ (A' : Type) [CommRing A'] [Algebra O A'] [IsCO O A'] (p' : A →ₐ[O] A') (p'' : A' →ₐ[O] R) (η : A'), Function.Surjective p' → p''.comp p' = p → (∀ x ∈ maximalIdeal A', x * η = 0) → p'' η = 0 →
          (∀ u : {u // wf u = j}, p' (ε u) = c u • η) → (∀ u, wf u ≠ j → p' (ε u) = 0) →
          ∃ (r' : Lift O rbar A') (α' : F.T → Matrix ι ι A'), IsFramed Φ r0.hom F L ρ (p'.comp i) r' α' ∧ r'.map p'' = r ∧ ∀ v, (α' v).map p'' = α v := by sorry
