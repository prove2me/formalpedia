-- Prove2me | Theorems.hex_40.hex_fb.Thm_Formalism_L2_SG_Pf_ProdEApprox_smul_sandwich
-- name    : Formalism.L2.SG.Pf.ProdEApprox.smul_sandwich
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:21:42.978631+00:00
-- url     : https://prove2.me/theorems/40fb5490-c54f-59c7-9076-9956d055f9c1
-- title:
--   Prod EApprox: smul sandwich
-- statement:
--   The Prod EApprox construction uses the smul sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/EntInSandwich.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/EntInSandwich.lean#L22-L23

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

theorem Formalism.L2.SG.Pf.ProdEApprox.smul_sandwich (e : L.Ep) (P X Q : Matrix (Fin n) (Fin n) L.Ep) : P * (e • X) * Q = e • (P * X * Q) := by sorry
