-- Prove2me | Theorems.hex_08.hex_c3.Thm_ScalablePassiveQRAM_Device_thermal_gibbs_vacancy
-- name    : ScalablePassiveQRAM.Device.thermal_gibbs_vacancy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:39:31.775591+00:00
-- url     : https://prove2.me/theorems/08c33f53-7fc1-559a-bb9b-7e5bdf13969f
-- title:
--   Thermal footprint vacancy: $1-\operatorname{tr}(\Pi_x\rho_{\beta,D})\le F_ne^{-\beta g}$
-- statement:
--   Let $n\ge1$, $\Omega>0$, and assume the effective gap $g=\Delta-\kappa$ is positive, where $\kappa$ is the maximal incident coupling weight of an auxiliary qubit (Eq. (63)). Let $\rho_{\beta,D}=\operatorname{tr}_{AB}\bigl(e^{-\beta K_D}/\operatorname{tr}e^{-\beta K_D}\bigr)$ be the thermal auxiliary marginal (Eq. (61)) and $F_n=10n^2+14n+12$ the footprint size (Eq. (53)).
--
--   For an address $x\in\{0,1\}^n$ let $\Pi_x$ be the projector of the auxiliary register onto configurations in which every qubit of the footprint $F_x$ is empty. Then for every $\beta\in\mathbb R$,
--
--   $$1-\operatorname{tr}\bigl(\Pi_x\rho_{\beta,D}\bigr)\le F_n\,e^{-\beta g}.$$
--
--   This is inequality (67) in the proof of Theorem 8. It follows from the operator bound $K_D\succeq K^x_{\mathrm{out},D}+P_{AB}+gN_x$ (Eq. (66)), with equality on the range of $\Pi_x$, together with the monotonicity of $\operatorname{tr}e^{-\beta K}$ in the Loewner order.
--
--   **Formalization Note** $\Pi_x$ is written as the diagonal matrix with entry $1$ on auxiliary configurations vanishing on every auxiliary qubit of `footprint n x`, and $0$ otherwise. For $\beta\le0$ the bound is trivial.
-- source:
--   Siddhartha Jain, Alexander Dalzell, Connor Hann, STOC 2027 submission #129 (October 2026), §4.2, proof of Theorem 8, Eqs. (66)–(67), p. 29

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance thGibbsVacDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thGibbsVacDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem thermal_gibbs_vacancy (n : ℕ) (hn : 1 ≤ n) (Ω Δ β : ℝ) (hΩ : 0 < Ω)
    (hg : 0 < Δ - kappa n Ω) (D : Database n) (x : Address n) :
    1 - (footprintSize n : ℝ) * Real.exp (-β * (Δ - kappa n Ω)) ≤
      (Matrix.diagonal (fun a : AuxBasis n =>
          if ∀ q : Auxiliary n, (Sum.inr (Sum.inl q) : Qubit n) ∈ footprint n x → a q = false
          then (1:ℂ) else 0) * thermalAux n Ω Δ β D).trace.re := by sorry

end ScalablePassiveQRAM.Device
