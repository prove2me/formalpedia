-- Prove2me | Theorems.hex_46.hex_6f.Thm_SandwichedRenyiRelativeEntropy_QuasiJensenSupport_quasiVar_haar_integrand_le
-- name    : SandwichedRenyiRelativeEntropy.QuasiJensenSupport.quasiVar_haar_integrand_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:35:40.856205+00:00
-- url     : https://prove2.me/theorems/466f2b02-9701-59e9-b0fe-734496742197
-- title:
--   Quasi Jensen Support: quasi Var haar integrand le
-- statement:
--   Pointwise variational bound for the Haar integrand of `jensen_haar_core` (`α > 1`):
--       conjugating the pair `ρ, σ` by the isometry `Vu = (1 ⊗ u) ∘ V` reduces
--       `Re quasiVar(gρ u, gσ u, H) ≤ Re Q_α(gρ u, gσ u)` to `quasiVar_le_quasi` on `ρ, σ`.
--       Extracted from `jensen_haar_core` so that the heavy isometric-conjugation rewrites
--       (`quasiVar_isometric_conj` / `sandwichedQuasi_isometric_conj` on the large tensor
--       terms) get their own heartbeat budget instead of exhausting the main proof's one.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L616-L679
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/ConcavitySupportCore.lean#L616-L679

import Definitions.hex_a9.hex_ab.Def_Quantum_QuantumEntropy_HaarTwirl
import Definitions.hex_58.hex_87.Def_Quantum_QuantumEntropy_Common_RpowContinuity
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
import Definitions.hex_ea.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_ConcavitySupportCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u
open SandwichedRenyiRelativeEntropy.QuasiJensenSupport
attribute [local irreducible] sandwichedQuasi quasiVar

theorem SandwichedRenyiRelativeEntropy.QuasiJensenSupport.quasiVar_haar_integrand_le
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    {ℋ_env : Type u} [Qudit ℋ_env] [Nontrivial ℋ_env]
    {α : ℝ} (hα_gt : 1 < α)
    {ρ σ : L ℋ} (hρ_nn : (0 : L ℋ) ≤ ρ) (hσ_nn : (0 : L ℋ) ≤ σ)
    (hσ_pd : σ ∈ pdSetLM (ℋ := ℋ))
    (V : ℋ →ₗ[ℂ] (𝒦 ⊗[ℂ] ℋ_env))
    (hV : (LinearMap.adjoint V).comp V = (1 : L ℋ))
    {Hopt : L (𝒦 ⊗[ℂ] ℋ_env)} (hHopt_nn : (0 : L (𝒦 ⊗[ℂ] ℋ_env)) ≤ Hopt)
    (u : unitary (L ℋ_env)) :
    (quasiVar α
        (TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L ℋ_env)) *
            ((V.comp ρ).comp (LinearMap.adjoint V)) *
          TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)))
        (TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L ℋ_env)) *
            ((V.comp σ).comp (LinearMap.adjoint V)) *
          TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)))
        Hopt).re ≤
      (sandwichedQuasi α
        (TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L ℋ_env)) *
            ((V.comp ρ).comp (LinearMap.adjoint V)) *
          TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)))
        (TensorProduct.map (LinearMap.id (M := 𝒦)) ((u : L ℋ_env)) *
            ((V.comp σ).comp (LinearMap.adjoint V)) *
          TensorProduct.map (LinearMap.id (M := 𝒦)) (star (u : L ℋ_env)))).re := by sorry
