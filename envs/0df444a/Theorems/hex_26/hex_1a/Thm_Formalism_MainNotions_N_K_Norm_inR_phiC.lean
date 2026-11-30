-- Prove2me | Theorems.hex_26.hex_1a.Thm_Formalism_MainNotions_N_K_Norm_inR_phiC
-- name    : Formalism.MainNotions.N.K.Norm.inR_phiC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:28:55.141351+00:00
-- url     : https://prove2.me/theorems/261ad38d-6121-5b9f-b6f2-aa8045708903
-- title:
--   Norm: in R phi C
-- statement:
--   The Norm construction uses the in R phi C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignNormalizedOfAdmitted.lean#L76-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/DesignNormalizedOfAdmitted.lean#L76-L105

import Definitions.hex_58.hex_41.Def_Formalism_AdmissibleDesigns_GlobalIndexTheoremPlacesOfRNAdm
import Definitions.hex_c4.hex_ef.Def_Formalism_AdmissibleDesigns_DesignOfAdmittedObjects
import Definitions.hex_e7.hex_75.Def_Formalism_AdmissibleDesigns_DesignNormalizedOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Norm
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Matrix Formalism.RepresentationBoundsCohomology.ringDataObjects Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.MainNotions.N
  Formalism.MainNotions.N.RepresentationBoundsCohomology Formalism.MainNotions.N.RepresentationBoundsCohomology.J8
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
open Classical

theorem Formalism.MainNotions.N.K.Norm.inR_phiC {P Q : Matrix (Fin D.R.nV) (Fin D.R.nV) (KK D.nd i)}
    (hconj : ∀ g, (rO D.nd i (rN i r ρ π) π g).map (toK D.nd i) = P * (rO D.nd i r π g).map (toK D.nd i) * Q)
    {a : D.nd.X i → MatN D.nd i} (ha : InR D.nd i r a) :
    InR D.nd i (rN i r ρ π) (phiC i π P Q a) ∧
      (phiC i π P Q a π).map (toK D.nd i) = P * (a π).map (toK D.nd i) * Q := by sorry
