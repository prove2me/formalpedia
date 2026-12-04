-- Prove2me | Theorems.hex_38.hex_0a.Thm_Formalism_L2_Ker_jetK_spec_deg
-- name    : Formalism.L2.Ker.jetK_spec_deg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:45:24.641923+00:00
-- url     : https://prove2.me/theorems/380a3960-2836-5ca6-9741-b21928f5535f
-- title:
--   Ker: jet K spec deg
-- statement:
--   The Ker construction uses the jet K spec deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RatKDeg.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/RatKDeg.lean#L57-L62

import Mathlib
import Definitions.hex_bb.hex_6a.Def_Formalism_LocalToGlobal_KernelLattices_RatKDeg
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions
variable {X : Fields} (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)

theorem Formalism.L2.Ker.jetK_spec_deg (dg : X.Tau → ℕ) (hrat : A.JetsRatDeg a b Sall D dg) (N : Submodule (𝓞 X.E) (Sp X.E a)) (N' : Submodule (𝓞 X.E) (Sp X.E b)) (c : ℕ)
    (x : HomE X.E a b) (hR : InRange Sall D c N N' x) (m : DVar X.Tau a b →₀ ℕ) (hm : ∀ τ, degAt m τ = dg τ) :
    A.σ₀ (A.jetK Sall N N' c x m) = (A.chiF a b N N')⁻¹ * jetC A.cD (A.thInd Sall N N' c x) m := by sorry
