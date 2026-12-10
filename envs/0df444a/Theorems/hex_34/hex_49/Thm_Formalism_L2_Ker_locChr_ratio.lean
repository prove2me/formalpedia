-- Prove2me | Theorems.hex_34.hex_49.Thm_Formalism_L2_Ker_locChr_ratio
-- name    : Formalism.L2.Ker.locChr_ratio
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T18:47:14.368793+00:00
-- url     : https://prove2.me/theorems/3449131d-8a4e-57bb-94df-fc7302fd9889
-- title:
--   Ker: loc Chr ratio
-- statement:
--   The Ker construction uses the loc Chr ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerHypAll.lean#L156-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerHypAll.lean#L156-L160

import Mathlib
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_f1.hex_a1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivConcrete
import Definitions.hex_c2.hex_33.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_RatKDeg
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Definitions.hex_17.hex_67.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerHypAll
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
open Classical

theorem Formalism.L2.Ker.locChr_ratio (hS : QSep Pr sel mu) {n n' : ℕ} (Λ : LevFam X.E X.K n Pr.vGs) (Θ : LevQFam X.E X.K n (QE sel (mu : Chr X.F X.E X.K)))
    (Λ' : LevFam X.E X.K n' Pr.vGs) (Θ' : LevQFam X.E X.K n' (QE sel (mu : Chr X.F X.E X.K))) (g : FrmG Λ Θ) (g' : FrmG Λ' Θ') :
    (((Λ'.chr g'.2.1 * Θ'.chr g'.2.2) * (Λ.chr g.2.1 * Θ.chr g.2.2)⁻¹ : X.Kˣ) : X.K) =
      ∏ w : rowSG Pr sel mu, locChr sel mu Λ' Θ' g' w * (locChr sel mu Λ Θ g w)⁻¹ := by sorry
