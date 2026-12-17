-- Prove2me | solution 1 for P2M_GlobalTheory_LieFilt_intAdapted_of_grCond__c29756e9ae0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:01:38.36785+00:00
-- url     : https://prove2.me/submissions/34142f98-e822-4196-893c-29fe9c873e06

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_20.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedOfGraded
import Theorems.hex_77.hex_b9.Thm_GlobalTheory_LieFilt_intAdapted_of_grCond
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
open GlobalTheory GlobalTheory.LieFilt
namespace GlobalTheory.LieFilt
theorem _root_.solution : ∀ {K : Type} [NormedField K] [IsUltrametricDist K] {κ : Type} [Fintype κ] (bl : κ → ℕ) {g : ℕ}
    (P : Matrix (Fin g) κ K), Function.Bijective P.mulVec → GrCond bl P → IntAdapted bl P :=
  by intro K _ _ κ _ bl g P hP hG; exact intAdapted_of_grCond bl P hP hG
end GlobalTheory.LieFilt
