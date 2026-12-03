-- Prove2me | Theorems.hex_20.hex_bd.Thm_Formalism_MainNotions_N_K_St_row_not_q
-- name    : Formalism.MainNotions.N.K.St.row_not_q
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T19:06:23.827732+00:00
-- url     : https://prove2.me/theorems/20bdcdbd-e0c3-5cff-8ae5-38ab519b4ae1
-- title:
--   St: row not q
-- statement:
--   The St construction uses the row not q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/SelmerInequalityOpen.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/SelmerInequalityOpen.lean#L35-L43

import Definitions.hex_09.hex_25.Def_Formalism_AdmissibleDesigns_SelmerInequalityOfInputs
import Definitions.hex_f7.hex_14.Def_Formalism_AdmissibleDesigns_TheoremN5OfNormalizedItems
import Definitions.hex_e7.hex_75.Def_Formalism_AdmissibleDesigns_DesignNormalizedOfAdmitted
import Definitions.hex_c4.hex_7d.Def_Formalism_AdmissibleDesigns_SelmerInequalityOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.St
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JT Formalism.RepresentationBoundsCohomology.JS Formalism.RepresentationBoundsCohomology.SplitClassesAll Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop cupFG)
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
open Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.RepresentationBoundsCohomology.SF
attribute [local instance 2000] Topo.fracTopology Topo.rTopology
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)

theorem Formalism.MainNotions.N.K.St.row_not_q (w : ℕ) (hw : w ∈ rowsN i dc) : w ∉ qsN i dc := by sorry
