-- Prove2me | Theorems.hex_19.hex_f4.Thm_Formalism_L2_SG_Pf_ProdEApprox_close
-- name    : Formalism.L2.SG.Pf.ProdEApprox.close
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:08:11.15594+00:00
-- url     : https://prove2.me/theorems/19f477c8-ed5f-4f48-b564-029abf87d031
-- title:
--   Prod EApprox: close
-- statement:
--   The Prod EApprox construction uses the close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/EntInSandwich.lean#L25-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/EntInSandwich.lean#L25-L160

import Mathlib
import Definitions.hex_eb.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxClose
import Definitions.hex_23.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_EntInSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
open Formalism.MainNotions.S.Loc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} {L : LocAt F E sig p} {n : ℕ}

theorem Formalism.L2.SG.Pf.ProdEApprox.close (ex ey : L.Ep) (hex : ex ∈ L.O) (hey : ey ∈ L.O) (hxx : ex * ex = ex) (hyy : ey * ey = ey)
    (hsum : ex + ey = 1) (hxy : ex * ey = 0)
    (N Ni Δ Δi Γ Γi : Matrix (Fin n) (Fin n) L.Ep) (hN : N * Ni = 1) (hN' : Ni * N = 1) (hΔ : Δ * Δi = 1)
    (hΓ : Γ * Γi = 1) (hΓ' : Γi * Γ = 1) (h1 h2 : GL (Fin n) L.Ep)
    (hh : (h1 : Matrix (Fin n) (Fin n) L.Ep) * N * (h2 : Matrix (Fin n) (Fin n) L.Ep) = N) (c : L.Fp) (hc0 : c ≠ 0) (hc : c ∈ 𝒪[L.Fp]) :
    ∃ c' : L.Fp, c' ≠ 0 ∧ c' ∈ 𝒪[L.Fp] ∧ ∀ (l ρ : GL (Fin n) L.Ep) (G : Matrix (Fin n) (Fin n) L.Ep),
      (∀ i j, i ≤ j → (((h1⁻¹ * l : GL (Fin n) L.Ep) : Matrix (Fin n) (Fin n) L.Ep) - 1) i j = 0) →
      (∀ i j, j ≤ i → (((ρ * h2⁻¹ : GL (Fin n) L.Ep) : Matrix (Fin n) (Fin n) L.Ep) - 1) i j = 0) →
      (l : Matrix (Fin n) (Fin n) L.Ep) * N * (ρ : Matrix (Fin n) (Fin n) L.Ep) = N →
      ex • (l : Matrix (Fin n) (Fin n) L.Ep) = ex • (Δ * G * Δi) →
      ey • (ρ : Matrix (Fin n) (Fin n) L.Ep) = ey • (Γi * G.transpose * Γ) →
      EntIn (latS L c') (G - (ex • (Δi * (h1 : Matrix (Fin n) (Fin n) L.Ep) * Δ) +
        ey • (Γ * (h2 : Matrix (Fin n) (Fin n) L.Ep) * Γi).transpose)) →
      EntIn (latS L c) (((h1⁻¹ * l : GL (Fin n) L.Ep) : Matrix (Fin n) (Fin n) L.Ep) - 1) ∧
        EntIn (latS L c) (((ρ * h2⁻¹ : GL (Fin n) L.Ep) : Matrix (Fin n) (Fin n) L.Ep) - 1) := by sorry
