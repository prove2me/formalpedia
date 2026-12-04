-- Prove2me | Theorems.hex_18.hex_d6.Thm_Formalism_L2_Col_clT_extEnt
-- name    : Formalism.L2.Col.clT_extEnt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:38:06.886791+00:00
-- url     : https://prove2.me/theorems/18d6693d-7f5e-5a9b-8a47-ca23569a7881
-- title:
--   Col: cl T ext Ent
-- statement:
--   The Col construction uses the cl T ext Ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiTgt.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainLawXiTgt.lean#L29-L48

import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_d0.hex_17.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnfoldEquiv
import Definitions.hex_c9.hex_c8.Def_Formalism_LocalToGlobal_Columns_ChainLawXiTgt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}

theorem Formalism.L2.Col.clT_extEnt {n c : ℕ} (κ₁ : Sp E n ≃ₗ[E] Sp E n) {l s : ℕ} (hl : l < n + c) (hs : s < n + c) :
    redP P (ocbBEnt n n q (clL_ext c κ₁).toLinearMap l s) =
      if l < n ∧ s < n then redP P (Loc.atN (κ₁ (Loc.eN E n s)) l) else if l = s then 1 else 0 := by sorry
