-- Prove2me | solution 1 for AeadNoLeaksBoringssl.publicOk_open_family_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-10T17:38:40.894515+00:00
-- url     : https://prove2.me/submissions/b1fd4515-af7c-46a3-81b6-f9bab61a0f74
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_01.hex_0c.Def_AeadNoLeaksBoringssl_SpecV2
import Theorems.hex_e0.hex_b2.Thm_AeadNoLeaksBoringssl_publicOk_open_family_v2_openv
import Theorems.hex_92.hex_45.Thm_AeadNoLeaksBoringssl_publicOk_open_family_v2_detached_open_gather

open AeadNoLeaksBoringssl

theorem solution :
    ∀ k : ChachaPolyBoringsslV2.Kind,
      publicOkV2 "EVP_AEAD_CTX_openv_detached" (ctxOpenvDetachedSpec (fr "EVP_AEAD_CTX_openv_detached") repC k) ∧
      publicOkV2 "EVP_AEAD_CTX_openv" (ctxOpenvSpec (fr "EVP_AEAD_CTX_openv") repC k) ∧
      publicOkV2 "EVP_AEAD_CTX_open" (ctxOpenSpec (fr "EVP_AEAD_CTX_open") repC k) ∧
      publicOkV2 "EVP_AEAD_CTX_open_gather" (ctxOpenGatherSpec (fr "EVP_AEAD_CTX_open_gather") repC k) := by
  intro k
  obtain ⟨hd, ho, hg⟩ := AeadNoLeaksBoringssl.publicOk_open_family_v2_detached_open_gather k
  exact ⟨hd, AeadNoLeaksBoringssl.publicOk_open_family_v2_openv k, ho, hg⟩
