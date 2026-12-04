-- Prove2me | Theorems.hex_1a.hex_e8.Thm_Formalism_L2_G_RelativeIndexFlags_latS_dual_eq
-- name    : Formalism.L2.G.RelativeIndexFlags.latS_dual_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:31:55.644049+00:00
-- url     : https://prove2.me/theorems/1ae81635-805d-5c02-bf9a-7c56c364a6b2
-- title:
--   Relative Index Flags: lat S dual eq
-- statement:
--   The Relative Index Flags construction uses the lat S dual eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L212-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IntegralWeylLatticeSpan/LatSOfLocBasis.lean#L212-L219

import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_f0.hex_50.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SelfDualPI
import Definitions.hex_c0.hex_2e.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_IntSplitOf
import Definitions.hex_25.hex_c3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocIdFr
import Definitions.hex_81.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_LatSOfLocBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
variable (v : HeightOneSpectrum (𝓞 F))
variable (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E)
variable {σ J}

theorem Formalism.L2.G.RelativeIndexFlags.latS_dual_eq {Lc Ld : Submodule (𝓞 E) (Fin n → E)} (hLd : (Ld : Set (Fin n → E)) = dualSet (σ : E →+* E) J Lc)
    (hle : Lc ≤ Ld) (hsd : SelfDualAt σ J v Lc) :
    latS (F := F) (v.adicCompletion F) (intV E v) Ld = latS (F := F) (v.adicCompletion F) (intV E v) Lc := by sorry
