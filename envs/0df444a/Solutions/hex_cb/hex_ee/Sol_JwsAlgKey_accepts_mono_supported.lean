-- Prove2me | solution 1 for JwsAlgKey.accepts_mono_supported
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:41:35.408882+00:00
-- url     : https://prove2.me/submissions/d097d726-abbe-4131-ba8e-f1d8a1dbe116

import Mathlib
import Definitions.hex_9e.hex_c6.Def_JwsAlgKey

namespace JwsAlgKey

theorem aux_main_accepts_mono_supported {Alg KeyId : Type} (supported supported' : List Alg)
    (keys : List (KeyRec Alg KeyId)) (op : Alg → KeyRec Alg KeyId → Prop)
    (alg : Alg) (kid : KeyId)
    (hsub : ∀ a, a ∈ supported' → a ∈ supported)
    (h : accepts ⟨supported', keys⟩ op alg kid) : accepts ⟨supported, keys⟩ op alg kid := by
  exact ⟨hsub _ h.1, h.2⟩

end JwsAlgKey

open JwsAlgKey

theorem solution {Alg KeyId : Type} (supported supported' : List Alg)
    (keys : List (KeyRec Alg KeyId)) (op : Alg → KeyRec Alg KeyId → Prop)
    (alg : Alg) (kid : KeyId)
    (hsub : ∀ a, a ∈ supported' → a ∈ supported)
    (h : accepts ⟨supported', keys⟩ op alg kid) : accepts ⟨supported, keys⟩ op alg kid :=
  JwsAlgKey.aux_main_accepts_mono_supported supported supported' keys op alg kid hsub h
