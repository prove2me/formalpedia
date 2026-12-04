-- Prove2me | Theorems.hex_2c.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_bc_mu
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.bc_mu
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:55:40.466574+00:00
-- url     : https://prove2.me/theorems/2c5141d4-5422-5f4e-812b-275aa00952fd
-- title:
--   Trace Integrality: bc mu
-- statement:
--   The Trace Integrality construction uses the bc mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColumnLatticeExactSlope.lean#L98-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ColumnLatticeExactSlope.lean#L98-L177

import Mathlib
import Definitions.hex_75.hex_18.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_MemDualCrdLat
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.Herm Formalism.L2.Geo.Def.G1
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [IsTotallyComplex E]
  [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.bc_mu (hc : CMData F E) (S : HSpace E) (hsig : S.SigOK) (hpos : S.IsPosDef) (hn : 0 < S.rank) [Algebra E K]
    (Q : HLat K) (hQ : Q.Good) (hcard : Fintype.card Q.ι = S.rank) (bc : S.V →+ Q.V)
    (bc_smul : ∀ (a : E) y, bc (a • y) = algebraMap E K a • bc y) (L : Submodule (𝓞 E) S.V) (hL : Submodule.IsLattice E L)
    (bc_L : Q.L = Submodule.span (𝓞 K) (bc '' (L : Set S.V)))
    (bc_norm : ∀ (v : InfinitePlace K) y, (majAt Q.b Q.X v (bc y) (bc y)).re = (v.embedding (algebraMap E K (S.hT y y))).re) :
    Q.mu = muDef (Pi.basisFun E (Fin S.rank)) (fun v => Formalism.L2.Geo.Def.frameOf (S.gram.map v.embedding)) (crdLat S L) := by sorry
