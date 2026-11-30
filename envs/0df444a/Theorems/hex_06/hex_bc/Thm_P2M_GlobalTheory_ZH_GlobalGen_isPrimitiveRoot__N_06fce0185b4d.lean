-- Prove2me | Theorems.hex_06.hex_bc.Thm_P2M_GlobalTheory_ZH_GlobalGen_isPrimitiveRoot__N_06fce0185b4d
-- name    : P2M_GlobalTheory_ZH_GlobalGen_isPrimitiveRoot__N_06fce0185b4d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:58:19.792747+00:00
-- url     : https://prove2.me/theorems/06bc088e-87a6-52b8-a5d5-960df499eb34
-- title:
--   P2 M Global Theory ZH Global Gen is Primitive Root  N 06fce0185b4d: P2 M Global Theory ZH Global Gen is Primitive Root  N 06fce0185b4d
-- statement:
--   The P2 M Global Theory ZH Global Gen is Primitive Root  N 06fce0185b4d construction uses the P2 M Global Theory ZH Global Gen is Primitive Root  N 06fce0185b4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsGlobalGenerators.lean#L32-L33

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)

theorem P2M_GlobalTheory_ZH_GlobalGen_isPrimitiveRoot__N_06fce0185b4d : IsPrimitiveRoot S.ζN S.N := by sorry

alias «GlobalTheory».«ZH».«GlobalGen».«isPrimitiveRoot_ζN» := P2M_GlobalTheory_ZH_GlobalGen_isPrimitiveRoot__N_06fce0185b4d
