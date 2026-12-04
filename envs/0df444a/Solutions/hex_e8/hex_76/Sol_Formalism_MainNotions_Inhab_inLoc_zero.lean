-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.inLoc_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:13:47.653128+00:00
-- url     : https://prove2.me/submissions/8b2cdb54-50ea-4a0a-9013-2f918f65f217

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_01.hex_de.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ClassRecordRowDimensionZero
import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
variable (D : D7) [∀ u j, Subsingleton ((D.fm u).lat j).V]
  (hM : ∀ u w h, (D.gat u w h).M = ⊥)
  (S : ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    ServedEmb D u w h)
variable {L : SizeData₂ D} (X : Inst D L) (Y : LatInst D) (K : Consts) [∀ u, Subsingleton (D.div.Nu u).V]
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    (w : HeightOneSpectrum (𝓞 K)) (A : Submodule (𝓞 K) V) : InLoc w A 0 :=
  ⟨1, fun h => w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by rw [smul_zero]; exact A.zero_mem⟩
end Formalism.MainNotions.Inhab
