-- Prove2me | Theorems.hex_44.hex_bb.Thm_Formalism_L2_DIV_bc_bcLat_le_locP
-- name    : Formalism.L2.DIV.bc_bcLat_le_locP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T09:42:32.05015+00:00
-- url     : https://prove2.me/theorems/44bb2a68-ebe3-5b9a-ba3d-013a07d644dc
-- title:
--   DIV: bc bc Lat le loc P
-- statement:
--   The DIV construction uses the bc bc Lat le loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L342-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L342-L349

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')

theorem Formalism.L2.DIV.bc_bcLat_le_locP {n : ℕ} (w' : HeightOneSpectrum (𝓞 K')) {A A' : Submodule (𝓞 K) (Fin n → K)}
    (h : A ≤ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal A') : bcLat j A ≤ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcLat j A') := by sorry
