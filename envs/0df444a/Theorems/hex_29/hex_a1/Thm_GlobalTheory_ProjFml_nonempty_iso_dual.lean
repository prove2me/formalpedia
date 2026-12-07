-- Prove2me | Theorems.hex_29.hex_a1.Thm_GlobalTheory_ProjFml_nonempty_iso_dual
-- name    : GlobalTheory.ProjFml.nonempty_iso_dual
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:45:26.172573+00:00
-- url     : https://prove2.me/theorems/29a127f8-afe2-51d8-92e1-1d6e03a65eb9
-- title:
--   Proj Fml: nonempty iso dual
-- statement:
--   The Proj Fml construction uses the nonempty iso dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PushforwardTwistHomDualIso.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PushforwardTwistHomDualIso.lean#L35-L47

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistHomModuleIsoStatement
import Definitions.hex_5b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardHomAdjunctionIsoStatement
import Definitions.hex_6d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushforwardTwistHomDualIso
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjFml

theorem GlobalTheory.ProjFml.nonempty_iso_dual (X Y : Scheme.{0}) (ρ : Y ⟶ X) (E : X.Modules) (r : ℕ) (h : IsVB E r)
    (M : LB Y) :
    Nonempty ((Scheme.Modules.pushforward ρ).obj (twist ((Scheme.Modules.pullback ρ).obj E) M) ≅
      homMod (dual E) ((Scheme.Modules.pushforward ρ).obj (twist (structureModule Y) M))) := by sorry
