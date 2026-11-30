-- Prove2me | Theorems.hex_23.hex_3d.Thm_LateralTheory_EtaleTrace_LPdCut_vanish
-- name    : LateralTheory.EtaleTrace.LPdCut.vanish
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:39.036066+00:00
-- url     : https://prove2.me/theorems/233d7cea-9d45-53a4-89cd-1f1e0c3a5cac
-- title:
--   LPd Cut: vanish
-- statement:
--   The LPd Cut construction uses the vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LPdCut.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/LPdCut.lean#L56-L62

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LPdCut

theorem LateralTheory.EtaleTrace.LPdCut.vanish (a9 : A9) (e8 : E8) (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k] (hq : IsUnit (q : k))
    {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p] (n i : ℤ)
    (hn : 2 * (d : ℤ) < n) : Subsingleton (Ht q (sch.obj X) n i) := by sorry
