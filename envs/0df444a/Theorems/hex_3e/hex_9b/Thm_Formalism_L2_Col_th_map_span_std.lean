-- Prove2me | Theorems.hex_3e.hex_9b.Thm_Formalism_L2_Col_th_map_span_std
-- name    : Formalism.L2.Col.th_map_span_std
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T17:41:26.303549+00:00
-- url     : https://prove2.me/theorems/3e9b1985-62e4-59a3-8aa4-c8138945237d
-- title:
--   Col: th map span std
-- statement:
--   The Col construction uses the th map span std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualEqStd.lean#L45-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoordLatticeSelfDualEqStd.lean#L45-L67

import Definitions.hex_e2.hex_64.Def_Formalism_LocalToGlobal_Columns_LocalLevelIsKOneEverywhere
import Definitions.hex_96.hex_c7.Def_Formalism_LocalToGlobal_Columns_TiedHK
import Definitions.hex_17.hex_e1.Def_Formalism_LocalToGlobal_Columns_ThBaseCompanion
import Definitions.hex_65.hex_7c.Def_Formalism_LocalToGlobal_Columns_CoordLatticeSelfDualEqStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Col.th_map_span_std {E V : Type} [Field E] [NumberField E] [StarRing E] [AddCommGroup V] [Module E V] [Module (𝓞 E) V]
    [IsScalarTower (𝓞 E) E V] {r r' : ℕ} (e : V ≃ₗ[E] (Fin r → E)) (b : Fin r' → V) (σ : Fin r' ≃ Fin r)
    (hb : ∀ a, e (b a) = Pi.single (σ a) (1 : E)) :
    (Submodule.span (𝓞 E) (Set.range b)).map ((e : V →ₗ[E] (Fin r → E)).restrictScalars (𝓞 E)) = stdLat E r := by sorry
