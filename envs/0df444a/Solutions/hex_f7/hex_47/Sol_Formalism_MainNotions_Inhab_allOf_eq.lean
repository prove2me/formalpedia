-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.allOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:08:53.101908+00:00
-- url     : https://prove2.me/submissions/f89ee581-f7ef-4bbc-9fe5-d153329e08c6

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Theorems.hex_4e.hex_c6.Thm_Formalism_MainNotions_Inhab_GAll_ext_val
import Theorems.hex_45.hex_f4.Thm_Formalism_MainNotions_Inhab_extension_by_zero_val_eq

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
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D D' : D7} {L : SizeData₂ D} {L' : SizeData₂ D'} (X : G.Inst D L) (X' : G.Inst D' L')
    (hR : D.R = D'.R) (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val)
    (hT2 : D.host.T2 = D'.host.T2) (hu0 : D.host.u0.val = D'.host.u0.val)
    (hcls : D.host.cls = D'.host.cls)
    (hhP : ∀ p, (G.hP D p).val = (G.hP D' p).val)
    (hsc : L.sc = L'.sc) (hSc : L.Sc = L'.Sc) (heta : L.etaSz = L'.etaSz)
    (hbs : ∀ (h t : G.HH D) (h' t' : G.HH D'), h.val = h'.val → t.val = t'.val → (X.bs h t).val = (X'.bs h' t').val)
    (hoff : ∀ j c (t : G.HH D) (t' : G.HH D'), t.val = t'.val → X.off j (c, t) = X'.off j (c, t'))
    (hkap : X.kapI = X'.kapI) (hep : X.ep = X'.ep)
    (haT : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      L.aT t = L'.aT t')
    (hbT : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      L.bT t = L'.bT t') : allOf X = allOf X' := by
  refine GAll.ext_val _ _ hR hTT hT2 hu0 hcls hhP hsc hSc heta hbs hoff hkap hep ?_ ?_
  · intro t t' ht
    exact extension_by_zero_val_eq hR hTT _ _ haT t t' ht
  · intro t t' ht
    exact extension_by_zero_val_eq hR hTT _ _ hbT t t' ht
end Formalism.MainNotions.Inhab
