-- Prove2me | Theorems.hex_3b.hex_6d.Thm_GlobalTheory_TrMultTransport_finLoc_transport
-- name    : GlobalTheory.TrMultTransport.finLoc_transport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:09:43.650617+00:00
-- url     : https://prove2.me/theorems/3b6d3e29-ec26-59aa-8d24-057c4846475a
-- title:
--   Tr Mult Transport: fin Loc transport
-- statement:
--   The Tr Mult Transport construction uses the fin Loc transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPureTensorsProductMeasureFiniteAdelic.lean#L84-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportPureTensorsProductMeasureFiniteAdelic.lean#L84-L105

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_27.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryClosureLocalComponentsOpen
import Definitions.hex_2a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPureTensorsProductMeasureFiniteAdelic
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TrMultTransport

theorem GlobalTheory.TrMultTransport.finLoc_transport {D : D7} {V V' : HSp D}
    (j : ∀ v, GLoc D.sp.cm.sig V.gram v ≃ₜ* GLoc D.sp.cm.sig V'.gram v) (Φ : GfC V ≃ₜ* GfC V')
    (hΦ : ∀ v g, Φ (locFin V v g) = locFin V' v (j v g)) (v : HeightOneSpectrum (𝓞 D.host.F)) (g : GfC V) :
    finLoc V' v (Φ g) = j v (finLoc V v g) := by sorry
