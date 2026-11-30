-- Prove2me | Theorems.hex_06.hex_b2.Thm_GlobalTheory_SubWp_enl_loc_eq
-- name    : GlobalTheory.SubWp.enl_loc_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:07:54.603889+00:00
-- url     : https://prove2.me/theorems/06b26efd-852c-53ce-a353-b9ad8fde784d
-- title:
--   Sub Wp: enl loc eq
-- statement:
--   The Sub Wp construction uses the enl loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BlockComplementIsSubAtEnlargement.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/BlockComplementIsSubAtEnlargement.lean#L13-L25

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
import Definitions.hex_90.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_CrystallineAtPlaces
import Definitions.hex_a6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockComplementIsSubAtEnlargement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
noncomputable section
open GlobalTheory GlobalTheory.SubWp

theorem GlobalTheory.SubWp.enl_loc_eq {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)}
    {hw : w ∈ placesOver D.host.E (D.nd.l i)} (C : Enl D i w hw) {k : ℕ}
    (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (χ : GE D.nd →* (D.nd.O i)ˣ) (g : Br.G D.nbr i w hw) :
    C.loc (twistM M χ) g =
      (C.inc.comp (Br.toLLK (D.nbr i w hw))) (toK D.nd i ((χ (decS D.nd w (Br.iota D.nbr i w hw g)) : (D.nd.O i)ˣ) : D.nd.O i)) •
        (mapM (toK D.nd i) M (decS D.nd w (Br.iota D.nbr i w hw g))).map (C.inc.comp (Br.toLLK (D.nbr i w hw))) := by sorry
